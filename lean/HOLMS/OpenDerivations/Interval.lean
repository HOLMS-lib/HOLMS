import HOLMS.OpenDerivations.Respect
import Mathlib.Order.WellFounded
import Mathlib.Data.Fintype.EquivFin

/-!
# The interval of models of a saturated structure

A saturated branch does not determine one countermodel but a whole range of
them. Keep the worlds and the marks of a structure satisfying the propositional
clauses, and let the relation vary: `Local.interval` characterizes the
relations for which the Hintikka clauses hold.

* From above, a true box must be transmitted along every edge.
* From below, every false box must have a witness.

These are conditions (iii) and (ii) in Rautenberg's definition of a model graph
(see Goré, *Tableau Methods for Modal and Temporal Logics*, section 4.11.2).
The relation recorded on the branch is one point of the interval; the
completeness proofs for GL and Grz choose another one. `Hintikka.shrink` is the
special case used there, and `wellFounded_of_tags` the common argument showing
that the chosen relation has no infinite chain.

This module is a Lean-specific development with no direct counterpart in HOL
Light.
-/

namespace HOLMS.OpenDerivations

variable {W : Type*}

namespace Signed

/-- The same worlds and marks with another relation. -/
-- HOL: no direct counterpart; change of relation in a signed structure.
def withRel (X : Signed W) (R' : W → W → Prop) : Signed W := { X with rel := R' }

/-- The local clauses do not depend on the relation. -/
-- HOL: no direct counterpart; invariance of the propositional clauses under a change of relation.
theorem Local.withRel {X : Signed W} (h : X.Local) (R' : W → W → Prop) :
    (X.withRel R').Local :=
  ⟨h.atom, h.falsum, h.verum, h.neg_pos, h.neg_neg, h.conj_pos, h.conj_neg, h.disj_pos,
   h.disj_neg, h.imp_pos, h.imp_neg, h.iff_pos, h.iff_neg⟩

/-- The relations that turn a locally coherent structure into a Hintikka
structure are exactly those between an upper bound given by the true boxes and
a lower bound given by the false ones. -/
-- HOL: no direct counterpart; bounds for the relations that give a countermodel.
theorem Local.interval {X : Signed W} (h : X.Local) (R' : W → W → Prop) :
    (X.withRel R').Hintikka ↔
      (∀ w ∈ X.worlds, ∀ v ∈ X.worlds, R' w v → ∀ a, X.pos (.box a) w → X.pos a v) ∧
      ∀ w ∈ X.worlds, ∀ a, X.neg (.box a) w → ∃ v ∈ X.worlds, R' w v ∧ X.neg a v :=
  ⟨fun h' => ⟨fun w hw v hv hwv a ha => h'.box_pos w hw a ha v hv hwv, h'.box_neg⟩,
   fun ⟨hup, hdown⟩ =>
    ⟨h.withRel R', fun w hw a ha v hv hwv => hup w hw v hv hwv a ha, hdown⟩⟩

/-- Edges can be removed from a Hintikka structure as long as every false box
keeps a witness. -/
-- HOL: no direct counterpart; case of `Local.interval` used for GL and Grz.
theorem Hintikka.shrink {X : Signed W} (h : X.Hintikka) {R' : W → W → Prop}
    (hsub : ∀ w v, R' w v → X.rel w v)
    (hwit : ∀ w ∈ X.worlds, ∀ a, X.neg (.box a) w → ∃ v ∈ X.worlds, R' w v ∧ X.neg a v) :
    (X.withRel R').Hintikka :=
  (h.toLocal.interval R').mpr
    ⟨fun w hw v hv hwv a ha => h.box_pos w hw a ha v hv (hsub w v hwv), hwit⟩

end Signed

/-- If every step of `R` carries a tag from a finite set, and no tag occurs
twice along a chain, then `R` has no infinite chain. -/
-- HOL: no direct counterpart; infinite analogue of the use of `WF_FINITE` in `gl_completeness.ml`.
theorem wellFounded_of_tags {α β : Type*} {R : α → α → Prop} {T : Set β} (hT : T.Finite)
    (tag : α → α → β → Prop) (htag : ∀ x y, R x y → ∃ b ∈ T, tag x y b)
    (hno : ∀ f : ℕ → α, (∀ n, R (f n) (f (n + 1))) → ∀ i j b, i < j →
      tag (f i) (f (i + 1)) b → tag (f j) (f (j + 1)) b → False) :
    WellFounded fun y x => R x y := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  refine ⟨fun ⟨f, hf⟩ => ?_⟩
  choose b hb ht using fun n => htag _ _ (hf n)
  have : Finite T := hT
  obtain ⟨i, j, hij, he⟩ := Finite.exists_ne_map_eq_of_infinite fun n => (⟨b n, hb n⟩ : T)
  have he : b i = b j := congrArg Subtype.val he
  rcases lt_or_gt_of_ne hij with h | h
  · exact hno f hf i j (b i) h (ht i) (he ▸ ht j)
  · exact hno f hf j i (b i) h (he ▸ ht j) (ht i)

end HOLMS.OpenDerivations
