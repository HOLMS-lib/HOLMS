import HOLMS.OpenDerivations.Respect

/-!
# The two readings of an open derivation

An open derivation of a calculus is an ordinary raw proof tree in which some
leaves are closed by an additional rule `"open"` that accepts any sequent.
Every such tree, whether closed, saturated, or half finished, is read in two
ways.

* As a proof (`proof_reading`): whoever refutes the root refutes an open leaf.
  Hence, if the open leaves are valid, so is the root. This uses soundness, and
  it is the only direction that uses the frame class.
* As a countermodel (`model_reading`): whoever refutes an open leaf refutes the
  root, with the same assignment. This uses invertibility of the rules.

`two_readings_K`, `two_readings_T`, and `two_readings_B` combine them for the
calculi of the repository; `two_readings_KGH` in `Guarded` covers the others.

The last part attaches to each leaf a candidate countermodel, whose worlds are
the labels. By `root_refuted_of_leaf`, if the candidate refutes the leaf, it
refutes the root as well, even if the leaf is not saturated. What to do when the
candidate fails is the subject of `Guided`.

This module is a Lean-specific development with no direct counterpart in HOL
Light.
-/

namespace HOLMS.OpenDerivations
open HOLMS.Labelled

variable {W : Type*}

/-! ## Open derivations as raw proof trees -/

/-- The rule that leaves a goal open: no premises, any conclusion. It plays the
role of the daimon in Girard's ludics. -/
-- HOL: no direct counterpart; rule that accepts any sequent as an open leaf.
inductive OpenStep : List RuleArgument → List Sequent → Sequent → Prop
  -- HOL: no direct counterpart; open leaf with an arbitrary conclusion.
  | intro (s) : OpenStep [] [] s

/-- The open rule has no premises. -/
-- HOL: no direct counterpart; inversion of `OpenStep`, used by `model_reading`.
theorem OpenStep.premises_nil {args ps s} (h : OpenStep args ps s) : ps = [] := by
  cases h; rfl

/-- The calculus `C` with open leaves allowed. An open derivation of `C` is a
valid tree of `withOpen C`. -/
-- HOL: no direct counterpart; calculus whose valid trees are the open derivations.
abbrev withOpen (C : Calculus) : Calculus := C.union (Calculus.singleton "open" OpenStep)

/-- The sequents left open in a raw tree, from left to right. -/
-- HOL: no direct counterpart; open leaves of a raw tree, as a list.
def openLeaves : ProofTree → List Sequent
  | .node s r ds => (if r.name = "open" then [s] else []) ++ (ds.map openLeaves).flatten

/-- Open leaves of a tree in terms of its root and its immediate subtrees. -/
-- HOL: no direct counterpart; recursive characterization of `openLeaves`.
theorem mem_openLeaves_node {s r ds L} :
    L ∈ openLeaves (.node s r ds) ↔
      (r.name = "open" ∧ L = s) ∨ ∃ d ∈ ds, L ∈ openLeaves d := by
  simp only [openLeaves, List.mem_append, List.mem_flatten, List.mem_map]
  constructor
  · rintro (h | ⟨_, ⟨d, hd, rfl⟩, h⟩)
    · split at h <;> simp_all
    · exact .inr ⟨d, hd, h⟩
  · rintro (⟨h, rfl⟩ | ⟨d, hd, h⟩)
    · simp [h]
    · exact .inr ⟨_, ⟨d, hd, rfl⟩, h⟩

/-- An open derivation without open leaves is a derivation. -/
-- HOL: no direct counterpart; from closed open derivations to ordinary derivations.
theorem valid_of_closed {C : Calculus} {t : ProofTree} (ht : Labelled.Valid (withOpen C) t)
    (h : openLeaves t = []) : Labelled.Valid C t := by
  induction ht with
  | @node s r ds step _ ih =>
      have hno : ∀ L, L ∉ openLeaves (.node s r ds) := by simp [h]
      refine .node ?_ fun d hd => ih d hd ?_
      · rcases step with step | step
        · exact step
        · exact (hno s (mem_openLeaves_node.mpr (.inl ⟨step.1, rfl⟩))).elim
      · exact List.eq_nil_iff_forall_not_mem.mpr fun L hL =>
          hno L (mem_openLeaves_node.mpr (.inr ⟨d, hd, hL⟩))

/-! ## The two readings, separately -/

/-- `X` reflects `C`: whoever realizes a premise of a step realizes its
conclusion. For Kripke models this is semantic invertibility of the rules. -/
-- HOL: no direct counterpart; invertibility of the rules, for signed structures.
def Signed.Reflects (X : Signed W) (C : Calculus) : Prop :=
  ∀ name args ps s, C name args ps s → ∀ p ∈ ps, ∀ ρ, X.Realizes ρ p → X.Realizes ρ s

/-- Reading as a proof: if `X` respects `C` and realizes the root, then it
realizes some open leaf. -/
-- HOL: no direct counterpart; soundness half of the two readings.
theorem proof_reading {C : Calculus} {X : Signed W} (hX : X.Respects C) {t : ProofTree}
    (ht : Labelled.Valid (withOpen C) t) {ρ : Label → W} (hρ : X.Realizes ρ t.conclusion) :
    ∃ L ∈ openLeaves t, ∃ ρ', X.Realizes ρ' L := by
  induction ht generalizing ρ with
  | @node s r ds step _ ih =>
      rcases step with step | step
      · obtain ⟨p, hp, ρ', _, hρ'⟩ := hX _ _ _ _ step ρ hρ
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hp
        obtain ⟨L, hL, hr⟩ := ih d hd hρ'
        exact ⟨L, mem_openLeaves_node.mpr (.inr ⟨d, hd, hL⟩), hr⟩
      · exact ⟨s, mem_openLeaves_node.mpr (.inl ⟨step.1, rfl⟩), ρ, hρ⟩

/-- The case without open leaves: a sequent realized by a structure that
respects the rules is not derivable. -/
-- HOL: no direct counterpart; underivability by a structure that respects the rules.
theorem Signed.Respects.not_derivable {C : Calculus} {X : Signed W}
    (hX : X.Respects C) {ρ s} (hs : X.Realizes ρ s) : ¬Derivable C s := by
  rintro ⟨t, ht, rfl⟩
  induction ht generalizing ρ with
  | node step _ ih =>
      obtain ⟨p, hp, ρ', _, hρ'⟩ := hX _ _ _ _ step ρ hs
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hp
      exact ih d hd hρ'

/-- Reading as a countermodel: if `X` reflects `C` and realizes an open leaf,
then it realizes the root with the same assignment. -/
-- HOL: no direct counterpart; invertibility half of the two readings.
theorem model_reading {C : Calculus} {X : Signed W} (hX : X.Reflects C)
    {t : ProofTree} (ht : Labelled.Valid (withOpen C) t) {L : Sequent} (hL : L ∈ openLeaves t)
    {ρ : Label → W} (hρ : X.Realizes ρ L) : X.Realizes ρ t.conclusion := by
  induction ht with
  | @node s r ds step _ ih =>
      rcases mem_openLeaves_node.mp hL with ⟨_, rfl⟩ | ⟨d, hd, hLd⟩
      · exact hρ
      · rcases step with step | step
        · exact hX _ _ _ _ step _ (List.mem_map.mpr ⟨d, hd, rfl⟩) ρ (ih d hd hLd)
        · have hnil := List.map_eq_nil_iff.mp step.2.premises_nil
          simp [hnil] at hd

/-! ## Invertibility of the rules of the repository -/

namespace Signed

/-- Reflecting a calculus passes to any calculus it includes. -/
-- HOL: no direct counterpart; transfer of `Signed.Reflects` along inclusions of calculi.
theorem Reflects.mono {X : Signed W} {C D : Calculus} (h : X.Reflects D)
    (hCD : C.Included D) : X.Reflects C := fun n a ps s hs => h n a ps s (hCD _ _ _ _ hs)

/-- Invertibility can be checked one rule family at a time. -/
-- HOL: no direct counterpart; compositional invertibility for unions of calculi.
theorem reflects_union {X : Signed W} {C D : Calculus} (h : X.Reflects C) (h' : X.Reflects D) :
    X.Reflects (C.union D) :=
  fun n a ps s hs => hs.elim (h n a ps s) (h' n a ps s)

/-- `reflects_union` for a list of rule families. -/
-- HOL: no direct counterpart; compositional invertibility for finite unions of calculi.
theorem reflects_unions {X : Signed W} {l : List Calculus} (h : ∀ C ∈ l, X.Reflects C) :
    X.Reflects (Calculus.unions l) := by
  induction l with
  | nil => exact fun _ _ _ _ hs => hs.elim
  | cons C l ih =>
      exact reflects_union (h C (by simp)) (ih fun D hD => h D (by simp [hD]))

/-- Invertibility for a single named rule schema. -/
-- HOL: no direct counterpart; invertibility for a calculus with one named rule.
theorem reflects_singleton {X : Signed W} {n : String} {σ : RuleSchema}
    (h : ∀ args ps s, σ args ps s → ∀ p ∈ ps, ∀ ρ, X.Realizes ρ p → X.Realizes ρ s) :
    X.Reflects (Calculus.singleton n σ) := fun _ args ps s hs => h args ps s hs.2

/-- The reflexivity rule only adds an atom, so every structure reflects it. -/
-- HOL: no direct counterpart; invertibility of the reflexivity rule.
theorem reflects_refl (X : Signed W) : X.Reflects reflCalculus := by
  refine reflects_singleton ?_
  rintro _ _ _ ⟨r, g, d, x⟩ p hp ρ h
  obtain rfl := List.mem_singleton.mp hp
  exact ⟨h.worlds, fun e he => h.rel e (by simp [he]), h.left, h.right⟩

/-- The symmetry rule only adds an atom, so every structure reflects it. -/
-- HOL: no direct counterpart; invertibility of the symmetry rule.
theorem reflects_symm (X : Signed W) : X.Reflects symmCalculus := by
  refine reflects_singleton ?_
  rintro _ _ _ ⟨r, g, d, x, y⟩ p hp ρ h
  obtain rfl := List.mem_singleton.mp hp
  exact ⟨h.worlds, fun e he => h.rel e (Multiset.mem_cons_of_mem he), h.left, h.right⟩

/-- All the rules of K are invertible in every Kripke model. -/
-- HOL: no direct counterpart; invertibility of the rules of K in Kripke models.
theorem ofModel_reflects_K (F : Frame W) (V : Valuation W) : (ofModel F V).Reflects K := by
  refine reflects_unions ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨reflects_unions ?_, reflects_singleton ?_, reflects_singleton ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      refine reflects_singleton ?_
      rintro _ _ _ ⟨⟩ p hp ρ h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      try rcases hp with rfl | rfl
      all_goals
        obtain ⟨hw, hr, hl, hd⟩ := h
        refine ⟨hw, hr, ?_, ?_⟩ <;> simp_all [ofModel, Form.holds] <;> tauto
  · rintro _ _ _ ⟨r, g, d, x, y, a⟩ p hp ρ h
    obtain rfl := List.mem_singleton.mp hp
    exact ⟨h.worlds, h.rel, fun φ hφ => h.left φ (Multiset.mem_cons_of_mem hφ), h.right⟩
  · rintro _ _ _ ⟨r, g, d, x, y, a, fresh⟩ p hp ρ h
    obtain rfl := List.mem_singleton.mp hp
    refine ⟨h.worlds, fun e he => h.rel e (by simp [he]), h.left, fun φ hφ => ?_⟩
    rcases Multiset.mem_cons.mp hφ with rfl | hφ
    · exact fun hb => h.right ⟨y, a⟩ (by simp) (hb _ (h.worlds y) (h.rel ⟨x, y⟩ (by simp)))
    · exact h.right φ (by simp [hφ])

end Signed

/-! ## The two readings, together -/

/-- The model `(F, V)` refutes the sequent `s` under some assignment. -/
-- HOL: no direct counterpart; existential form of `Sequent.Counterexample`.
def Refuted (F : Frame W) (V : Valuation W) (s : Sequent) : Prop :=
  ∃ ρ : LabelAssignment W, ρ.Respects F ∧ s.Counterexample F V ρ

/-- Refutation in terms of realizations. -/
-- HOL: no direct counterpart; relates `Refuted` to realizations.
theorem refuted_iff {F : Frame W} {V : Valuation W} {s : Sequent} :
    Refuted F V s ↔ ∃ ρ, (Signed.ofModel F V).Realizes ρ s :=
  ⟨fun ⟨ρ, h⟩ => ⟨ρ, Signed.realizes_ofModel.mpr h⟩,
   fun ⟨ρ, h⟩ => ⟨ρ, Signed.realizes_ofModel.mp h⟩⟩

/-- The two readings for any calculus whose rules are sound and invertible in
the model at hand. -/
-- HOL: no direct counterpart; the two readings, for a calculus sound and invertible in a model.
theorem two_readings {C : Calculus} {F : Frame W} {V : Valuation W}
    (h₁ : (Signed.ofModel F V).Respects C) (h₂ : (Signed.ofModel F V).Reflects C)
    {t : ProofTree} (ht : Labelled.Valid (withOpen C) t) :
    Refuted F V t.conclusion ↔ ∃ L ∈ openLeaves t, Refuted F V L := by
  simp only [refuted_iff]
  exact ⟨fun ⟨_, h⟩ => proof_reading h₁ ht h, fun ⟨L, hL, ρ, h⟩ => ⟨ρ, model_reading h₂ ht hL h⟩⟩

/-- For every open derivation in K and every Kripke model, the root is refuted
iff some open leaf is. -/
-- HOL: no direct counterpart; the two readings for labelled K.
theorem two_readings_K {t : ProofTree} (ht : Labelled.Valid (withOpen K) t)
    (F : Frame W) (V : Valuation W) :
    Refuted F V t.conclusion ↔ ∃ L ∈ openLeaves t, Refuted F V L :=
  two_readings (Signed.ofModel_respects_K F V) (Signed.ofModel_reflects_K F V) ht

/-- The two readings for T, on reflexive frames. -/
-- HOL: no direct counterpart; the two readings for labelled T.
theorem two_readings_T {t : ProofTree} (ht : Labelled.Valid (withOpen T) t)
    (F : Frame W) (hF : REFLEXIVE F.worlds F.rel) (V : Valuation W) :
    Refuted F V t.conclusion ↔ ∃ L ∈ openLeaves t, Refuted F V L :=
  two_readings
    (Signed.respects_union.mpr ⟨Signed.ofModel_respects_K F V, Signed.respects_refl hF⟩)
    (Signed.reflects_union (Signed.ofModel_reflects_K F V) (Signed.reflects_refl _)) ht

/-- The two readings for B, on reflexive symmetric frames. -/
-- HOL: no direct counterpart; the two readings for labelled B.
theorem two_readings_B {t : ProofTree} (ht : Labelled.Valid (withOpen B) t)
    (F : Frame W) (hr : REFLEXIVE F.worlds F.rel) (hs : SYMMETRIC F.worlds F.rel)
    (V : Valuation W) :
    Refuted F V t.conclusion ↔ ∃ L ∈ openLeaves t, Refuted F V L :=
  two_readings
    (Signed.respects_union.mpr ⟨Signed.respects_union.mpr
      ⟨Signed.ofModel_respects_K F V, Signed.respects_refl hr⟩, Signed.respects_symm hs⟩)
    (Signed.reflects_union (Signed.reflects_union (Signed.ofModel_reflects_K F V)
      (Signed.reflects_refl _)) (Signed.reflects_symm _)) ht

/-! ## The candidate countermodel of a leaf -/

/-- A sequent as a signed structure: its labels are the worlds, its relational
atoms the edges, its formulas the marks. -/
-- HOL: no direct counterpart; `HOLMS_COLLECT_COUNTERMODEL` (`gen_decid.ml`) reads in this
-- way a goal on which the search is stuck.
def ofSequent (L : Sequent) : Signed Label where
  worlds := Set.univ
  rel x y := ⟨x, y⟩ ∈ L.relations
  pos A x := ⟨x, A⟩ ∈ L.left
  neg A x := ⟨x, A⟩ ∈ L.right

/-- The frame of the candidate countermodel of a leaf. -/
-- HOL: no direct counterpart; frame of the candidate countermodel.
def candidateFrame (L : Sequent) : Frame Label := (ofSequent L).frame

/-- The valuation of the candidate countermodel of a leaf: an atom holds at a
label iff the leaf has it on the left. -/
-- HOL: no direct counterpart; valuation of the candidate countermodel.
def candidateVal (L : Sequent) : Valuation Label := (ofSequent L).val

/-- The leaf is refuted by its own candidate, each label denoting itself. -/
-- HOL: no direct counterpart; success condition for the candidate countermodel.
def SelfRefuting (L : Sequent) : Prop :=
  L.Counterexample (candidateFrame L) (candidateVal L) id

/-- In any open derivation of K, a leaf refuted by its candidate gives a
countermodel of the root. The leaf need not be saturated. -/
-- HOL: no direct counterpart; transport of a countermodel from a leaf to the root.
theorem root_refuted_of_leaf {t : ProofTree} (ht : Labelled.Valid (withOpen K) t)
    {L : Sequent} (hL : L ∈ openLeaves t) (h : SelfRefuting L) :
    t.conclusion.Counterexample (candidateFrame L) (candidateVal L) id :=
  (Signed.realizes_ofModel.mp (model_reading
    (Signed.ofModel_reflects_K (candidateFrame L) (candidateVal L)) ht hL
    (Signed.realizes_ofModel.mpr ⟨fun _ => trivial, h⟩))).2

end HOLMS.OpenDerivations
