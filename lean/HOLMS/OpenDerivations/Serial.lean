import HOLMS.OpenDerivations.Completeness

/-!
# Deontic logic D

Seriality is not a Horn clause, since it asserts the existence of a world. Its
rule introduces a fresh label: from `xRy, Γ ⇒ Δ` with `y` fresh infer `Γ ⇒ Δ`.
The general scheme still applies, because the rule only adds an atom.

This module is a Lean-specific development with no direct counterpart in HOL
Light.
-/

namespace HOLMS.OpenDerivations
open HOLMS.Labelled

/-- The rule for seriality. The label `x` need not occur in the sequent, hence
the condition that `y` differs from `x`. -/
-- HOL: no direct counterpart; rule induced by `SERIAL` (`ad_hoc_correspondence.ml`).
inductive SerialStep : List RuleArgument → List Sequent → Sequent → Prop
  -- HOL: no direct counterpart; addition of an edge to a fresh label.
  | intro (r g d) (x y : Label) (hne : y ≠ x) (fresh : y ∉ (Sequent.mk r g d).labels) :
      SerialStep [.label x, .label y] [⟨⟨x, y⟩ ::ₘ r, g, d⟩] ⟨r, g, d⟩

/-- The rule family for seriality. -/
-- HOL: no direct counterpart; singleton packaging of `SerialStep`.
def serialCalculus : Calculus := Calculus.singleton "serial" SerialStep

/-- The labelled calculus for D: K with the seriality rule. -/
-- HOL: no direct counterpart; labelled calculus for the logic of `D_AX` (`d_completeness.ml`).
def calcD : Calculus := K.union serialCalculus

/-- The shared core of the calculi is available in `calcD`. -/
-- HOL: no direct counterpart; core availability for `calcD`.
instance : HasCore calcD := ⟨Calculus.included_union_left _ _⟩

/-- Every label of a sequent is below the canonical fresh label. -/
-- HOL: no direct counterpart; freshness helper for `extraD`.
theorem lt_fresh {s : Sequent} {l : Label} (h : l ∈ s.labels) : l < s.fresh :=
  Nat.lt_succ_of_le (Finset.le_sup (f := id) h)

/-- The extra moves of D give each label a new successor. -/
-- HOL: no direct counterpart; relational moves for D.
def extraD : ExtraMoves calcD Label where
  move x s := {⟨⟨x, max s.fresh (x + 1)⟩ ::ₘ s.relations, s.left, s.right⟩}
  cover x s := by
    refine .step ⟨⟨"serial", _⟩, .inr ⟨rfl, .intro s.relations s.left s.right x
      (max s.fresh (x + 1)) ?_ fun h => ?_⟩⟩ fun p hp => .hole (by simpa using hp)
    · exact (lt_of_lt_of_le (Nat.lt_succ_self x) (le_max_right _ _)).ne'
    · exact absurd (lt_fresh h) (not_lt.mpr (le_max_left _ _))
  keeps := by
    rintro x s p rfl o ho
    cases o <;> simp_all [Has]

/-- A serial structure respects the seriality rule. -/
-- HOL: no direct counterpart; soundness of the seriality rule.
theorem respects_serial {W : Type*} {X : Signed W} (h : SERIAL X.worlds X.rel) :
    X.Respects serialCalculus := by
  refine Signed.respects_singleton.mpr ?_
  rintro _ _ _ ⟨r, g, d, x, y, hne, fresh⟩ ρ hρ
  obtain ⟨v, hv, hxv⟩ := h _ (hρ.worlds x)
  obtain ⟨hupd, hw', hr', hl', hd'⟩ := hρ.update fresh hv
  refine ⟨_, List.mem_singleton.mpr rfl, Function.update ρ y v, hupd, hw', ?_, hl', hd'⟩
  intro e he
  rcases Multiset.mem_cons.mp he with rfl | he
  · simpa [hne.symm] using hxv
  · exact hr' e he

/-- Soundness and completeness of labelled D for serial frames. -/
-- HOL: no direct counterpart; sequent form of `D_formula` in `Systems`.
theorem D_iff {s : Sequent} :
    Derivable calcD s ↔ ∀ F : Frame Label, SERIAL F.worlds F.rel → s.ValidOn F := by
  constructor
  · intro hd F hF V ρ hρ hc
    exact (Signed.respects_union.mpr
      ⟨Signed.ofModel_respects_K F V, respects_serial hF⟩).not_derivable
      (Signed.realizes_ofModel.mpr ⟨hρ, hc⟩) hd
  · intro hv
    by_contra hs
    obtain ⟨f, hf, hH, hr⟩ := exists_respecting extraD hs
    obtain ⟨h1, h2⟩ := Signed.realizes_ofModel.mp (hH.realizes_model hr)
    refine hv _ (fun x _ => ?_) _ _ h1 h2
    obtain ⟨m, _, hm⟩ := hf.extra x 0
    exact ⟨max (f m).fresh (x + 1), trivial, m + 1, by
      rw [Set.mem_singleton_iff.mp hm]; exact Multiset.mem_cons_self _ _⟩

end HOLMS.OpenDerivations
