import HOLMS.OpenDerivations.Guided
import HOLMS.OpenDerivations.Information

/-!
# Finished leaves

For the six logics of `Information`, this module attaches to every leaf a
candidate countermodel (`Mode.candidate`) and says when it works. The worlds are
the labels, and the relation is computed from what the labels know.

* Formulas disappear from a leaf when they are decomposed. `Supported L x φ` says
  that the formulas now present still guarantee `φ` at the label `x`.
* A false `□a` at `x` does not always need a new label. Some label already present
  may do as a witness, if it has received all that `x` sends, if `a` is false
  there, and if it knows the guard. The pair formed by what `x` sends and by `a` is
  then *served* (`Mode.Served`). This is the loop check.
* A leaf is *finished* (`Mode.Finished`) if its formulas are decomposed, no atom is
  on both sides, what has been received is true, and all the pairs are served.

At a finished leaf the candidate is a countermodel
(`Mode.Finished.selfRefuting`). `LoopCheck` shows that the search always reaches
finished leaves, or closes.

This module is a Lean-specific development with no direct counterpart in HOL
Light.
-/

namespace HOLMS.OpenDerivations
open HOLMS.Labelled

/-! ## Supported marks -/

/-- The formulas of the sequent guarantee the signed formula `φ` at the label `x`. -/
-- HOL: no direct counterpart; marks that survive the decomposition of formulas.
inductive Supported (L : Sequent) : Label → SignedForm → Prop
  -- The formula is present.
  -- HOL: no direct counterpart; formula of the sequent.
  | mark {x φ} (h : Marked L x φ) : Supported L x φ
  -- The formula has been replaced by those of a premise of its rule.
  -- HOL: no direct counterpart; decomposed formula.
  | pieces {x φ l} (hφ : Decomposable φ.2) (hl : l ∈ pieces φ)
      (h : ∀ ψ ∈ l, Supported L x ψ) : Supported L x φ
  -- A false box has a recorded successor as witness.
  -- HOL: no direct counterpart; false box to which the box-right rule has been applied.
  | succ {x y a} (he : ⟨x, y⟩ ∈ L.relations) (h : Supported L y (false, a)) :
      Supported L x (false, .box a)

/-- True boxes are never decomposed, so the supported ones are those present. -/
-- HOL: no direct counterpart; inversion of `Supported` at true boxes.
theorem supported_box {L : Sequent} {x b} :
    Supported L x (true, .box b) ↔ ⟨x, .box b⟩ ∈ L.left := by
  constructor
  · intro h
    cases h with
    | mark h => exact h
    | pieces h => exact h.elim
  · exact fun h => .mark h

/-- Atoms are never decomposed, so the supported ones are those present. -/
-- HOL: no direct counterpart; inversion of `Supported` at atoms.
theorem supported_atom {L : Sequent} {x s p} :
    Supported L x (s, .atom p) ↔ Marked L x (s, .atom p) := by
  constructor
  · intro h
    cases h with
    | mark h => exact h
    | pieces h => exact h.elim
  · exact fun h => .mark h

/-- A sequent as a signed structure with the supported marks. Its worlds are the
labels up to the largest one that occurs; there is always at least the world `0`. -/
-- HOL: no direct counterpart; finer version of `ofSequent`.
def supported (L : Sequent) : Signed Label where
  worlds := {x | x < L.fresh}
  rel x y := ⟨x, y⟩ ∈ L.relations
  pos A x := Supported L x (true, A)
  neg A x := Supported L x (false, A)

/-! ## The candidate of a leaf -/

/-- The frame of the candidate countermodel of a leaf, for the logic `m`: a label
sees those that have received all that it sends. -/
-- HOL: no direct counterpart; candidate frame computed from what labels know.
def Mode.candidate (m : Mode) (L : Sequent) : Frame Label where
  worlds := {x | x < L.fresh}
  rel x y := x < L.fresh ∧ y < L.fresh ∧ (supported L).Informed m x y

/-- The assignment of the candidate: each label that occurs denotes itself. The
others, which do not matter, may have to denote the world `0`. -/
-- HOL: no direct counterpart; total assignment into the worlds of the candidate.
def anchor (L : Sequent) (x : Label) : Label := if x < L.fresh then x else 0

/-- The values of `anchor` are below the canonical fresh label. -/
-- HOL: no direct counterpart; range of `anchor`.
theorem anchor_lt (L : Sequent) (x) : anchor L x < L.fresh := by
  unfold anchor; split
  · assumption
  · exact Nat.succ_pos _

/-- Labels denote worlds of the candidate. -/
-- HOL: no direct counterpart; `anchor_lt` as a condition on label assignments.
theorem anchor_respects (m : Mode) (L : Sequent) :
    LabelAssignment.Respects (m.candidate L) (anchor L) := anchor_lt L

/-- A label that occurs denotes itself. -/
-- HOL: no direct counterpart; value of `anchor` at the labels of the sequent.
theorem anchor_eq {L : Sequent} {x} (h : x ∈ L.labels) : anchor L x = x := by
  simp [anchor, lt_fresh h]

/-- The leaf is refuted by its candidate for the logic `m`. For K this is a
different candidate from the one of `SelfRefuting`, which only has the recorded
edges. -/
-- HOL: no direct counterpart; success condition for the candidate countermodel.
def Mode.SelfRefuting (m : Mode) (L : Sequent) : Prop :=
  L.Counterexample (m.candidate L) (candidateVal L) (anchor L)

/-! ## The loop check -/

/-- The pair `(C, a)` is served: a label that sends `C` and has a false `□a` needs no
new label, because some `y` already present has received `C`, has a false `a`, and
knows the guard. The edge ending in `y` makes sure that `y` remains a label when its
formulas are decomposed. -/
-- HOL: condition tested by `loop_witness` (`gen_decid.ml`) for K4 and S4.
def Mode.Served (m : Mode) (L : Sequent) (C : Set Form) (a : Form) : Prop :=
  ∃ x y, ⟨x, y⟩ ∈ L.relations ∧ C ⊆ (supported L).received m y ∧ Supported L y (false, a) ∧
    ∀ c, Form.box c ∈ m.guard a → c ∈ (supported L).sent m y

/-- Nothing useful is left to do at the leaf. -/
-- HOL: no direct counterpart; saturation with a loop check.
structure Mode.Finished (m : Mode) (L : Sequent) : Prop where
  /-- Only atoms and boxes are present. -/
  -- HOL: no direct counterpart; clause for the propositional rules.
  decomposed : ∀ x φ, Marked L x φ → ¬Decomposable φ.2
  /-- No atom is on both sides at the same label. -/
  -- HOL: no direct counterpart; clause for the initial sequents.
  coherent : ∀ x p, Marked L x (true, .atom p) → Marked L x (false, .atom p) → False
  /-- What a label has received is true there. -/
  -- HOL: no direct counterpart; clause for box-left and the relational rules.
  delivered : ∀ y, ∀ b ∈ (supported L).received m y, Supported L y (true, b)
  /-- Each false box is served by some label, not necessarily a successor. -/
  -- HOL: no direct counterpart; clause for box-right.
  served : ∀ x a, Marked L x (false, .box a) → m.Served L ((supported L).sent m x) a

namespace Mode.Finished
variable {m : Mode} {L : Sequent}

/-- At a finished leaf a supported formula with a propositional rule is supported
through one of the premises of the rule. -/
-- HOL: no direct counterpart; inversion of `Supported` at finished leaves.
theorem inv (h : m.Finished L) {x φ} (hφ : Supported L x φ) (hd : Decomposable φ.2) :
    ∃ l ∈ pieces φ, ∀ ψ ∈ l, Supported L x ψ := by
  cases hφ with
  | mark hm => exact (h.decomposed _ _ hm hd).elim
  | pieces _ hl h => exact ⟨_, hl, h⟩
  | succ => exact hd.elim

/-- The supported marks of a finished leaf satisfy the propositional clauses. -/
-- HOL: no direct counterpart; propositional saturation of a finished leaf.
theorem toLocal (h : m.Finished L) : (supported L).Local := by
  have inv := fun x φ (hd : Decomposable φ.2) (hφ : Supported L x φ) => h.inv hφ hd
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro x _
  · exact fun a h1 h2 => h.coherent x a (supported_atom.mp h1) (supported_atom.mp h2)
  · intro hp; simpa [supported, pieces, and_comm] using inv x (true, .falsum) trivial hp
  · intro hp; simpa [supported, pieces, and_comm] using inv x (false, .verum) trivial hp
  · intro a hp; simpa [supported, pieces, and_comm] using inv x (true, .neg a) trivial hp
  · intro a hp; simpa [supported, pieces, and_comm] using inv x (false, .neg a) trivial hp
  · intro a b hp; simpa [supported, pieces, and_comm] using inv x (true, .conj a b) trivial hp
  · intro a b hp; simpa [supported, pieces, and_comm] using inv x (false, .conj a b) trivial hp
  · intro a b hp; simpa [supported, pieces, and_comm] using inv x (true, .disj a b) trivial hp
  · intro a b hp; simpa [supported, pieces, and_comm] using inv x (false, .disj a b) trivial hp
  · intro a b hp; simpa [supported, pieces, and_comm] using inv x (true, .imp a b) trivial hp
  · intro a b hp; simpa [supported, pieces, and_comm] using inv x (false, .imp a b) trivial hp
  · intro a b hp; simpa [supported, pieces, and_comm] using inv x (true, .iff a b) trivial hp
  · intro a b hp; simpa [supported, pieces, and_comm] using inv x (false, .iff a b) trivial hp

/-- The supported marks of a finished leaf satisfy all the Hintikka clauses, for
the relation of the candidate. -/
-- HOL: no direct counterpart; saturation of a finished leaf with respect to its candidate.
theorem hintikka (h : m.Finished L) : ((supported L).withRel (m.candidate L).rel).Hintikka := by
  have hH : ((supported L).withRel ((supported L).Informed m)).Hintikka := by
    refine h.toLocal.informed (fun y _ => h.delivered y) fun x _ a ha => ?_
    have hlt : ∀ {x y : Label}, ⟨x, y⟩ ∈ L.relations → y < L.fresh :=
      fun he => lt_fresh (edge_labels he).2
    cases ha with
    | mark hm =>
        obtain ⟨_, y, he, hC, hay, hg⟩ := h.served x a hm
        exact ⟨y, hlt he, hay, .inr ⟨hC, hg⟩⟩
    | pieces hd => exact hd.elim
    | succ he hay => exact ⟨_, hlt he, hay, .inl (.edge he)⟩
  refine hH.shrink (fun _ _ hxy => hxy.2.2) fun x hx a ha => ?_
  obtain ⟨y, hy, hxy, hay⟩ := hH.box_neg x hx a ha
  exact ⟨y, hy, ⟨hx, hy, hxy⟩, hay⟩

/-- A finished leaf is refuted by its candidate. -/
-- HOL: no direct counterpart; countermodel read off a finished leaf.
theorem selfRefuting (h : m.Finished L) : m.SelfRefuting L := by
  have hr : ((supported L).withRel (m.candidate L).rel).Realizes (anchor L) L := by
    refine ⟨anchor_lt L, fun e he => ?_, fun φ hφ => ?_, fun φ hφ => ?_⟩
    · obtain ⟨h1, h2⟩ := edge_labels he
      rw [anchor_eq h1, anchor_eq h2]
      exact ⟨lt_fresh h1, lt_fresh h2, (Signed.Flow.edge he).informed⟩
    · rw [anchor_eq (marked_labels (φ := (true, φ.formula)) hφ)]
      exact .mark hφ
    · rw [anchor_eq (marked_labels (φ := (false, φ.formula)) hφ)]
      exact .mark hφ
  have hv : ((supported L).withRel (m.candidate L).rel).val = candidateVal L := by
    funext p x; exact propext supported_atom
  have := (Signed.realizes_ofModel.mp (h.hintikka.realizes_model hr)).2
  rwa [hv] at this

end Mode.Finished

end HOLMS.OpenDerivations
