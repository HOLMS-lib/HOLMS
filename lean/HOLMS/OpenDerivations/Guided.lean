import HOLMS.OpenDerivations.Branch
import HOLMS.OpenDerivations.Readings
import HOLMS.OpenDerivations.Uniform

/-!
# Proof search guided by the candidate countermodel

Each leaf of an open derivation in K has a candidate countermodel. If the
candidate fails, it does so because of some *error*: a formula on the left that
is false in it, or a formula on the right that is true. An error of minimal size
tells which rule to apply, and `Repair` is the search that applies it.

* `exists_repair`: if the candidate fails, a repair step is possible.
* `Repair.adds_something`: every premise of a repair step contains something
  that the conclusion does not.
* `leaf_trichotomy` follows: either the candidate of the leaf is a countermodel,
  or some rule closes the leaf, or some rule has only productive premises.

`NormalForm` proves that this search always terminates.

This module is a Lean-specific development with no direct counterpart in HOL
Light.
-/

namespace HOLMS.OpenDerivations
open HOLMS.Labelled

/-! ## Signed formulas in a sequent -/

/-- Add a signed formula at the label `x`. -/
-- HOL: no direct counterpart; insertion of a signed formula in a sequent.
def put (x : Label) : SignedForm → Sequent → Sequent
  | (true, A), s => ⟨s.relations, ⟨x, A⟩ ::ₘ s.left, s.right⟩
  | (false, A), s => ⟨s.relations, s.left, ⟨x, A⟩ ::ₘ s.right⟩

/-- Add several signed formulas at the label `x`. -/
-- HOL: no direct counterpart; iterated form of `put`.
def putAll (x : Label) (l : List SignedForm) (s : Sequent) : Sequent := l.foldr (put x) s

/-- The formula occurs at the label `x`, on the side given by its sign. -/
-- HOL: no direct counterpart; occurrence of a signed formula in a sequent.
def Marked (s : Sequent) (x : Label) : SignedForm → Prop
  | (true, A) => ⟨x, A⟩ ∈ s.left
  | (false, A) => ⟨x, A⟩ ∈ s.right

/-- Adding a formula leaves the relational atoms unchanged. -/
-- HOL: no direct counterpart; simplification lemma for `put`.
theorem put_relations (x φ s) : (put x φ s).relations = s.relations := by
  obtain ⟨_ | _, A⟩ := φ <;> rfl

/-- Adding formulas leaves the relational atoms unchanged. -/
-- HOL: no direct counterpart; simplification lemma for `putAll`.
theorem putAll_relations (x l s) : (putAll x l s).relations = s.relations := by
  induction l with
  | nil => rfl
  | cons φ l ih => exact (put_relations _ _ _).trans ih

/-- Occurrences after adding a formula. -/
-- HOL: no direct counterpart; occurrences after `put`.
theorem marked_put {x y φ ψ s} : Marked (put x φ s) y ψ ↔ (y = x ∧ ψ = φ) ∨ Marked s y ψ := by
  obtain ⟨_ | _, A⟩ := φ <;> obtain ⟨_ | _, B⟩ := ψ <;> simp [put, Marked]

/-- Occurrences after adding several formulas. -/
-- HOL: no direct counterpart; occurrences after `putAll`.
theorem marked_putAll {x y l ψ s} :
    Marked (putAll x l s) y ψ ↔ (y = x ∧ ψ ∈ l) ∨ Marked s y ψ := by
  induction l with
  | nil => simp [putAll]
  | cons φ l ih =>
      have : putAll x (φ :: l) s = put x φ (putAll x l s) := rfl
      rw [this, marked_put, ih, List.mem_cons]; tauto

/-- An occurrence can be singled out. -/
-- HOL: no direct counterpart; exposes a principal formula.
theorem exists_put {s x φ} (h : Marked s x φ) : ∃ c, s = put x φ c := by
  obtain ⟨r, g, d⟩ := s
  obtain ⟨_ | _, A⟩ := φ
  · obtain ⟨d', rfl⟩ := Multiset.exists_cons_of_mem h; exact ⟨⟨r, g, d'⟩, rfl⟩
  · obtain ⟨g', rfl⟩ := Multiset.exists_cons_of_mem h; exact ⟨⟨r, g', d⟩, rfl⟩

/-- The label of an occurrence is a label of the sequent. -/
-- HOL: no direct counterpart; labels of occurrences, for freshness arguments.
theorem marked_labels {s x φ} (h : Marked s x φ) : x ∈ s.labels := by
  obtain ⟨_ | _, A⟩ := φ <;>
    simp only [Sequent.labels, Finset.mem_union, Finset.mem_image, Multiset.mem_toFinset]
  · exact .inr ⟨_, h, rfl⟩
  · exact .inl (.inr ⟨_, h, rfl⟩)

/-- The ends of an edge are labels of the sequent. -/
-- HOL: no direct counterpart; labels of edges, for freshness arguments.
theorem edge_labels {s : Sequent} {e} (h : e ∈ s.relations) :
    e.source ∈ s.labels ∧ e.target ∈ s.labels := by
  constructor <;> simp only [Sequent.labels, Finset.mem_union, Finset.mem_biUnion,
    Multiset.mem_toFinset] <;> exact .inl (.inl ⟨e, h, by simp⟩)

/-- The uniform notation is faithful: `pieces` describes a reduction of K, and one
different from box-right. -/
-- HOL: no direct counterpart; relates `pieces` to the propositional rules of K.
theorem decompose_reduction (x : Label) (φ : SignedForm) (h : Decomposable φ.2) (c : Sequent) :
    ∃ t, KReduction t (put x φ c) ((pieces φ).map fun l => putAll x l c) ∧
      ∀ y a, t ≠ .boxRight y a := by
  obtain ⟨r, g, d⟩ := c
  obtain ⟨_ | _, A⟩ := φ <;> cases A <;> first | exact h.elim | skip
  · exact ⟨_, .falsumRight r g d x, by simp⟩
  · exact ⟨_, .verumRight r g d x, by simp⟩
  · exact ⟨_, .negRight r g d x _, by simp⟩
  · exact ⟨_, .conjRight r g d x _ _, by simp⟩
  · exact ⟨_, .disjRight r g d x _ _, by simp⟩
  · exact ⟨_, .impRight r g d x _ _, by simp⟩
  · exact ⟨_, .iffRight r g d x _ _, by simp⟩
  · exact ⟨_, .falsumLeft r g d x, by simp⟩
  · exact ⟨_, .verumLeft r g d x, by simp⟩
  · exact ⟨_, .negLeft r g d x _, by simp⟩
  · exact ⟨_, .conjLeft r g d x _ _, by simp⟩
  · exact ⟨_, .disjLeft r g d x _ _, by simp⟩
  · exact ⟨_, .impLeft r g d x _ _, by simp⟩
  · exact ⟨_, .iffLeft r g d x _ _, by simp⟩

/-- `pieces` describes a primitive step of K. -/
-- HOL: no direct counterpart; `decompose_reduction` as a step of K.
theorem decompose_step (x : Label) (φ : SignedForm) (h : Decomposable φ.2) (c : Sequent) :
    back K (put x φ c) ((pieces φ).map fun l => putAll x l c) :=
  let ⟨_, ht, _⟩ := decompose_reduction x φ h c; ht.toStep

/-! ## Errors of the candidate -/

/-- The formula occurs at `x`, but the candidate countermodel of the sequent
disagrees with its sign. -/
-- HOL: no direct counterpart; disagreement between a sequent and its candidate.
def IsError (s : Sequent) (x : Label) (φ : SignedForm) : Prop :=
  Marked s x φ ∧ ¬Agrees (candidateFrame s) (candidateVal s) x φ

/-- The candidate is a countermodel iff it makes no error. -/
-- HOL: no direct counterpart; relates errors to `SelfRefuting`.
theorem selfRefuting_iff {s : Sequent} : SelfRefuting s ↔ ∀ x φ, ¬IsError s x φ := by
  constructor
  · rintro h x ⟨_ | _, A⟩ ⟨hm, he⟩
    · exact he (h.right ⟨x, A⟩ hm)
    · exact he (h.left ⟨x, A⟩ hm)
  · intro h
    have h' : ∀ x φ, Marked s x φ → Agrees (candidateFrame s) (candidateVal s) x φ :=
      fun x φ hm => by_contra fun he => h x φ ⟨hm, he⟩
    exact ⟨fun _ he => he, fun φ hφ => h' φ.label (true, φ.formula) hφ,
      fun φ hφ => h' φ.label (false, φ.formula) hφ⟩

/-- An error of minimal size. -/
-- HOL: no direct counterpart; the errors that the guided search repairs.
structure SmallestError (s : Sequent) (x : Label) (φ : SignedForm) : Prop where
  /-- It is an error. -/
  -- HOL: no direct counterpart; error clause.
  error : IsError s x φ
  /-- No error is smaller. -/
  -- HOL: no direct counterpart; minimality clause.
  least : ∀ y ψ, IsError s y ψ → size φ.2 ≤ size ψ.2

/-- Below the size of a smallest error the candidate agrees with all the marks. -/
-- HOL: no direct counterpart; minimality, in the form used by the proofs.
theorem SmallestError.agrees {s x φ} (h : SmallestError s x φ) {y ψ} (hm : Marked s y ψ)
    (hlt : size ψ.2 < size φ.2) : Agrees (candidateFrame s) (candidateVal s) y ψ :=
  by_contra fun he => absurd (h.least y ψ ⟨hm, he⟩) (not_le.mpr hlt)

/-- If the candidate fails, it has a smallest error. -/
-- HOL: no direct counterpart; existence of an error to repair.
theorem exists_smallestError {s : Sequent} (h : ¬SelfRefuting s) :
    ∃ x φ, SmallestError s x φ := by
  classical
  have hex : ∃ n x φ, IsError s x φ ∧ size φ.2 = n := by
    by_contra hnone
    exact h (selfRefuting_iff.mpr fun x φ he => hnone ⟨_, x, φ, he, rfl⟩)
  obtain ⟨x, φ, he, hn⟩ := Nat.find_spec hex
  exact ⟨x, φ, he, fun y ψ hy => hn ▸ Nat.find_min' hex ⟨y, ψ, hy, rfl⟩⟩

/-! ## The guided search -/

/-- A step of the guided search: the rule for a smallest error. When there are
several smallest errors, or several successors at which a true box fails, any of
them can be chosen. -/
-- HOL: no direct counterpart; steps of the guided search.
inductive Repair : Sequent → List Sequent → Prop
  -- A propositional rule decomposes the error.
  -- HOL: no direct counterpart; propositional step.
  | decompose (x φ c) (hred : Decomposable φ.2) (herr : SmallestError (put x φ c) x φ) :
      Repair (put x φ c) ((pieces φ).map fun l => putAll x l c)
  -- An atom is on both sides: the leaf is closed.
  -- HOL: no direct counterpart; closing step.
  | close (s x a) (h1 : Marked s x (true, .atom a)) (h2 : Marked s x (false, .atom a)) :
      Repair s []
  -- A false box holds in the candidate: it gets a new successor.
  -- HOL: no direct counterpart; box-right step.
  | witness (r g d) (x y a) (fresh : y ∉ (Sequent.mk r g (⟨x, .box a⟩ ::ₘ d)).labels)
      (herr : SmallestError ⟨r, g, ⟨x, .box a⟩ ::ₘ d⟩ x (false, .box a)) :
      Repair ⟨r, g, ⟨x, .box a⟩ ::ₘ d⟩ [⟨⟨x, y⟩ ::ₘ r, g, ⟨y, a⟩ ::ₘ d⟩]
  -- A true box fails at a successor in the candidate: it is transmitted there.
  -- HOL: no direct counterpart; box-left step.
  | transmit (s x y b) (he : ⟨x, y⟩ ∈ s.relations) (herr : SmallestError s x (true, .box b))
      (hb : ¬Form.holds (candidateFrame s) (candidateVal s) b y) :
      Repair s [put y (true, b) s]

/-- Repair steps are steps of K. -/
-- HOL: no direct counterpart; the guided search follows the rules of K.
theorem Repair.back {s ps} (h : Repair s ps) : back K s ps := by
  cases h with
  | decompose x φ c hred _ => exact decompose_step x φ hred c
  | close s x a h1 h2 =>
      obtain ⟨r, g, d⟩ := s
      obtain ⟨g', rfl⟩ := Multiset.exists_cons_of_mem h1
      obtain ⟨d', rfl⟩ := Multiset.exists_cons_of_mem h2
      exact (KReduction.identity r g' d' x (.atom a)).toStep
  | witness r g d x y a fresh _ => exact (KReduction.boxRight r g d x y a fresh).toStep
  | transmit s x y b he herr _ =>
      have hin := herr.error.1
      obtain ⟨r, g, d⟩ := s
      obtain ⟨g', rfl⟩ := Multiset.exists_cons_of_mem hin
      obtain ⟨r', rfl⟩ := Multiset.exists_cons_of_mem he
      exact (KReduction.boxLeft r' g' d x y b).toStep

/-- If the candidate is not a countermodel, a repair step is possible. -/
-- HOL: no direct counterpart; the guided search never gets stuck.
theorem exists_repair {s : Sequent} (h : ¬SelfRefuting s) : ∃ ps, Repair s ps := by
  obtain ⟨x, ⟨sg, A⟩, herr⟩ := exists_smallestError h
  obtain ⟨hm, he⟩ := herr.error
  by_cases hred : Decomposable A
  · obtain ⟨c, rfl⟩ := exists_put hm
    exact ⟨_, .decompose x _ c hred herr⟩
  cases A <;> first | exact (hred trivial).elim | skip
  case atom a =>
    cases sg
    · -- An atom on the right is an error only if it is also on the left.
      exact ⟨_, .close s x a (not_not.mp he) hm⟩
    · -- An atom on the left holds in the candidate by definition.
      exact (he hm).elim
  case box b =>
    cases sg
    · obtain ⟨r, g, d⟩ := s
      obtain ⟨d', rfl⟩ := Multiset.exists_cons_of_mem hm
      exact ⟨_, .witness r g d' x _ b (Sequent.fresh_not_mem _) herr⟩
    · have : ∃ y, (⟨x, y⟩ : RelAtom) ∈ s.relations ∧
          ¬Form.holds (candidateFrame s) (candidateVal s) b y := by
        by_contra hnone
        exact he fun y _ hxy => by_contra fun hb => hnone ⟨y, hxy, hb⟩
      obtain ⟨y, hxy, hb⟩ := this
      exact ⟨_, .transmit s x y b hxy herr hb⟩

/-! ## Repair steps are productive -/

/-- Every item of `p` already occurs in `L`, multiplicities aside. -/
-- HOL: no direct counterpart; premises that make no progress.
def AddsNothing (p L : Sequent) : Prop :=
  (∀ a ∈ p.relations, a ∈ L.relations) ∧ (∀ φ ∈ p.left, φ ∈ L.left) ∧ ∀ φ ∈ p.right, φ ∈ L.right

/-- `AddsNothing` in terms of signed formulas. -/
-- HOL: no direct counterpart; signed form of `AddsNothing`.
theorem AddsNothing.marked {p L x φ} (h : AddsNothing p L) (hm : Marked p x φ) : Marked L x φ := by
  obtain ⟨_ | _, A⟩ := φ
  · exact h.2.2 _ hm
  · exact h.2.1 _ hm

/-- Every premise of a repair step adds something to the conclusion. Otherwise
the formulas that the rule should add would already be there; being smaller than
the error, they would agree with the candidate, and so would the error. -/
-- HOL: no direct counterpart; the guided search always makes progress.
theorem Repair.adds_something {s ps} (h : Repair s ps) : ∀ p ∈ ps, ¬AddsNothing p s := by
  intro p hp hno
  cases h with
  | decompose x φ c hred herr =>
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hp
      exact herr.error.2 ((agrees_iff_pieces _ _ _ φ hred).mpr ⟨l, hl, fun ψ hψ =>
        herr.agrees (hno.marked (marked_putAll.mpr (.inl ⟨rfl, hψ⟩)))
          (pieces_smaller φ hred l hl ψ hψ).1⟩)
  | close => simp at hp
  | witness r g d x y a fresh _ =>
      obtain rfl := List.mem_singleton.mp hp
      exact fresh (edge_labels (hno.1 _ (Multiset.mem_cons_self _ _))).2
  | transmit s x y b he herr hb =>
      obtain rfl := List.mem_singleton.mp hp
      exact hb (herr.agrees (ψ := (true, b)) (hno.marked (marked_put.mpr (.inl ⟨rfl, rfl⟩)))
        (Nat.lt_succ_self _))

/-- For any leaf of a derivation in K, either its candidate is a countermodel,
or there is a rule all of whose premises add something new. If that rule has no
premises, it closes the leaf. -/
-- HOL: no direct counterpart; the possible outcomes at a leaf.
theorem leaf_trichotomy (L : Sequent) :
    SelfRefuting L ∨ ∃ ps, back K L ps ∧ ∀ p ∈ ps, ¬AddsNothing p L :=
  or_iff_not_imp_left.mpr fun h =>
    let ⟨ps, hstep⟩ := exists_repair h; ⟨ps, hstep.back, hstep.adds_something⟩

end HOLMS.OpenDerivations
