import HOLMS.OpenDerivations.Guarded

/-!
# Provability logic GL

`calcGL` has the box-right rule guarded by `□A`, that is, from
`xRy, y:□A, Γ ⇒ Δ, y:A` with `y` fresh infer `Γ ⇒ Δ, x:□A`, and the transitivity
rule. The guarded rule is R□-L in Negri, *Proofs and countermodels in
non-classical logics* (2014); the irreflexivity rule used there is not needed
here.

`GL_iff` proves soundness and completeness for transitive converse well-founded
frames. The countermodel is found in the interval of models of the limit
(`exists_GL`): its relation is the transitive closure of the witness steps.

This module is a Lean-specific development. In HOL Light, completeness is proved
for the axiomatic calculus.
-/

namespace HOLMS.OpenDerivations
open HOLMS.Labelled

variable {W : Type*}

/-- The guard of GL: at the witness of a false `□A`, the formula `□A` is true. -/
-- HOL: hypothesis introduced by `MATCH_BOX_RIGHT_MODIFIED_TAC` (`gl_decid.ml`).
def loeb : Guard := fun a => [.box a]

/-- The labelled calculus for GL. -/
-- HOL: no direct counterpart; labelled calculus for the logic of `GL_AX` (`gl_completeness.ml`).
def calcGL : Calculus := KGH loeb {transHorn}

/-- Transitive converse well-founded frames, as in the statement of
`HOLMS.MODAL_TRANSNT`. -/
-- HOL: `TRANSNT` (`gl_completeness.ml`), without the requirement `(W,R) IN FRAME`.
def GLFrame (F : Frame W) : Prop :=
  TRANSITIVE F.worlds F.rel ∧ WellFounded fun x y => F.rel y x

/-- On a GL frame a false box has a maximal witness, which satisfies the guard. -/
-- HOL: one direction of `HOLDS_BOX_EQ` (`gl_decid.ml`), stated there for finite frames.
theorem GLFrame.witnesses {F : Frame W} (hF : GLFrame F) (V : Valuation W) :
    (Signed.ofModel F V).Witnesses loeb := by
  intro w hw a hn
  have hne : ({v | v ∈ F.worlds ∧ F.rel w v ∧ ¬Form.holds F V a v} : Set W).Nonempty := by
    by_contra h
    refine hn fun v hv hwv => ?_
    by_contra hav
    exact h ⟨v, hv, hwv, hav⟩
  obtain ⟨v, ⟨hv, hwv, hav⟩, hmin⟩ := hF.2.has_min _ hne
  refine ⟨v, hv, hwv, hav, ?_⟩
  simp only [loeb, List.mem_singleton, forall_eq]
  intro u hu hvu
  by_contra hau
  exact hmin u ⟨hu, hF.1 w v u hw hv hu hwv hvu, hau⟩ hvu

/-- The clauses of GL hold on its frames. -/
-- HOL: no direct counterpart; transitivity of the GL frames, as a clause.
theorem GLFrame.holdsIn {F : Frame W} (hF : GLFrame F) :
    ∀ h ∈ ({transHorn} : Set Horn), h.HoldsIn F.worlds F.rel := by
  simp only [Set.mem_singleton_iff, forall_eq]
  exact horn_trans.mpr hF.1

/-- The two readings for GL, on every GL frame and for every open derivation. -/
-- HOL: no direct counterpart; the two readings for GL.
theorem two_readings_GL {t : ProofTree} (ht : Labelled.Valid (withOpen calcGL) t) {F : Frame W}
    (hF : GLFrame F) (V : Valuation W) :
    Refuted F V t.conclusion ↔ ∃ L ∈ openLeaves t, Refuted F V L :=
  two_readings_KGH ht F V (hF.witnesses V) hF.holdsIn

/-- The interval of models of a structure that respects the rules of GL contains
a GL frame, provided that only finitely many boxes are marked false. The
relation is the transitive closure of the witness steps. No chain of witness
steps uses the same box twice, because the guard makes the box true from the
first witness on. -/
-- HOL: no direct counterpart; choice of a GL frame in the interval of models.
theorem Signed.Hintikka.exists_GL {X : Signed W} (h : X.Hintikka) (hw : ∀ w, w ∈ X.worlds)
    (hG : X.Witnesses loeb) (htr : TRANSITIVE X.worlds X.rel) {T : Set Form} (hT : T.Finite)
    (hbox : ∀ a w, X.neg (.box a) w → a ∈ T) :
    ∃ R' : W → W → Prop, (X.withRel R').Hintikka ∧ GLFrame ⟨X.worlds, R'⟩ := by
  let step : W → W → Form → Prop := fun x y a =>
    X.rel x y ∧ X.neg (.box a) x ∧ X.pos (.box a) y ∧ X.neg a y
  let R : W → W → Prop := fun x y => ∃ a, step x y a
  have hwf : WellFounded fun y x => R x y := by
    refine wellFounded_of_tags hT step (fun x y ⟨a, ha⟩ => ⟨a, hbox a x ha.2.1, ha⟩) ?_
    intro f hf i j a hij h1 h2
    have hchain : ∀ k, i + 1 ≤ k → X.rel (f (i + 1)) (f (k + 1)) := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => obtain ⟨_, hb, _⟩ := hf (i + 1); exact hb
      | succ k _ ih =>
          obtain ⟨_, hb, _⟩ := hf (k + 1)
          exact htr _ _ _ (hw _) (hw _) (hw _) ih hb
    exact h.consistent (hw _)
      (h.box_pos _ (hw _) a h1.2.2.1 _ (hw _) (hchain j hij)) h2.2.2.2
  refine ⟨fun x y => Relation.TransGen (fun y x => R x y) y x, h.shrink ?_ ?_, ?_, hwf.transGen⟩
  · intro x y hxy
    induction hxy with
    | single hb => obtain ⟨_, hb, _⟩ := hb; exact hb
    | tail _ hb ih => obtain ⟨_, hb, _⟩ := hb; exact htr _ _ _ (hw _) (hw _) (hw _) hb ih
  · intro x hx a ha
    obtain ⟨v, hv, h1, h2, h3⟩ := hG x hx a ha
    exact ⟨v, hv, .single ⟨a, h1, ha, h3 _ (by simp [loeb]), h2⟩, h2⟩
  · intro x y z _ _ _ hxy hyz
    exact hyz.trans hxy

/-- Soundness and completeness of labelled GL for transitive converse
well-founded frames. The sequent must have no relational atoms; in particular,
the theorem applies to formulas. -/
-- HOL: no direct counterpart; sequent form of `GL_formula` in `Systems`.
theorem GL_iff {s : Sequent} (h0 : s.relations = 0) :
    Derivable calcGL s ↔ ∀ F : Frame Label, GLFrame F → s.ValidOn F := by
  constructor
  · intro hd F hF V ρ hρ hc
    exact (respects_KGH (Signed.hintikka_ofModel F V) (hF.witnesses V) hF.holdsIn).not_derivable
      (Signed.realizes_ofModel.mpr ⟨hρ, hc⟩) hd
  · intro hv
    by_contra hs
    obtain ⟨X, hw, hH, hG, hT, hr, hN⟩ := exists_limit loeb {transHorn} hs
      (polar_of_ruleClosed (ruleClosed_sequentClosure s) (by simp [loeb]))
      (within_sequentClosure s)
    obtain ⟨R', hH', hF⟩ := hH.exists_GL hw hG (horn_trans.mp (hT _ rfl))
      (finite_boxed (sequentClosure s)) (fun a w ha => hN _ w ha)
    obtain ⟨h1, h2⟩ := Signed.realizes_ofModel.mp (hH'.realizes_model (ρ := id) (s := s)
      ⟨hr.worlds, by simp [h0], hr.left, hr.right⟩)
    exact hv _ hF _ _ h1 h2

end HOLMS.OpenDerivations
