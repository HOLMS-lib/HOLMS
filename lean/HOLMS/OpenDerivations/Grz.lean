import HOLMS.OpenDerivations.Guarded

/-!
# Grzegorczyk logic Grz

`calcGrz` has the box-right rule guarded by `□(A → □A)`, that is, from
`xRy, y:□(A → □A), Γ ⇒ Δ, y:A` with `y` fresh infer `Γ ⇒ Δ, x:□A`, and the rules
for reflexivity and transitivity. This is the rule R□Z of Dyckhoff and Negri
(*A cut-free sequent system for Grzegorczyk logic, with an application to the
Gödel-McKinsey-Tarski embedding*, 2016).

`Grz_iff` proves soundness and completeness for reflexive, transitive, weakly
converse well-founded frames. The countermodel is found in the interval of
models of the limit (`exists_Grz`): its relation is the reflexive transitive
closure of the witness steps that are necessary, a step for `x:□A` being
unnecessary when `A` is already false at `x`.

This module is a Lean-specific development. In HOL Light, completeness is proved
for the axiomatic calculus.
-/

namespace HOLMS.OpenDerivations
open HOLMS.Labelled

variable {W : Type*}

/-- The guard of Grz: at the witness of a false `□A`, the formula `□(A → □A)` is
true. -/
-- HOL: no direct counterpart; the subformula `Box (p --> Box p)` of `GRZ_SCHEMA`
-- (`ad_hoc_correspondence.ml`).
def grz : Guard := fun a => [.box (.imp a (.box a))]

/-- The labelled calculus for Grz. -/
-- HOL: no direct counterpart; labelled calculus for the logic of `S4GRZ_AX` (`grz_boolos.ml`).
def calcGrz : Calculus := KGH grz {reflHorn, transHorn}

/-- Reflexive, transitive, weakly converse well-founded frames, as in the
statement of `HOLMS.MODAL_RTWN`. -/
-- HOL: `RTWN` (`grz_modular.ml`), without the requirement `(W,R) IN FRAME`.
def GrzFrame (F : Frame W) : Prop :=
  REFLEXIVE F.worlds F.rel ∧ TRANSITIVE F.worlds F.rel ∧ WWF fun x y => F.rel y x

/-- On a Grz frame a false box has a maximal witness, which satisfies the guard. -/
-- HOL: no direct counterpart; analogue for Grz of `GLFrame.witnesses`.
theorem GrzFrame.witnesses {F : Frame W} (hF : GrzFrame F) (V : Valuation W) :
    (Signed.ofModel F V).Witnesses grz := by
  obtain ⟨_, htr, hwf⟩ := hF
  have hwf := (wwf_iff_wellFounded_strict _).mp hwf
  intro w hw a hn
  have hne : ({v | v ∈ F.worlds ∧ F.rel w v ∧ ¬Form.holds F V a v} : Set W).Nonempty := by
    by_contra h
    refine hn fun v hv hwv => ?_
    by_contra hav
    exact h ⟨v, hv, hwv, hav⟩
  obtain ⟨v, ⟨hv, hwv, hav⟩, hmin⟩ := hwf.has_min _ hne
  refine ⟨v, hv, hwv, hav, ?_⟩
  simp only [grz, List.mem_singleton, forall_eq]
  intro u hu hvu hau z hz huz
  by_contra haz
  have hvz := htr v u z hv hu hz hvu huz
  by_cases hzv : z = v
  · subst hzv
    have huz' : u ≠ z := fun e => hav (e ▸ hau)
    exact hwf.asymm.asymm u z ⟨huz', hvu⟩ ⟨huz'.symm, huz⟩
  · exact hmin z ⟨hz, htr w v z hw hv hz hwv hvz, haz⟩ ⟨hzv, hvz⟩

/-- The clauses of Grz hold on its frames. -/
-- HOL: no direct counterpart; reflexivity and transitivity of the Grz frames, as clauses.
theorem GrzFrame.holdsIn {F : Frame W} (hF : GrzFrame F) :
    ∀ h ∈ ({reflHorn, transHorn} : Set Horn), h.HoldsIn F.worlds F.rel := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
  exact ⟨horn_refl.mpr hF.1, horn_trans.mpr hF.2.1⟩

/-- The two readings for Grz, on every Grz frame and for every open derivation. -/
-- HOL: no direct counterpart; the two readings for Grz.
theorem two_readings_Grz {t : ProofTree} (ht : Labelled.Valid (withOpen calcGrz) t) {F : Frame W}
    (hF : GrzFrame F) (V : Valuation W) :
    Refuted F V t.conclusion ↔ ∃ L ∈ openLeaves t, Refuted F V L :=
  two_readings_KGH ht F V (hF.witnesses V) hF.holdsIn

/-- The interval of models of a structure that respects the rules of Grz
contains a Grz frame, provided that only finitely many boxes are marked false.
The relation is the reflexive transitive closure of the necessary witness
steps, those where `A` is not already false at the world with the false `□A`. -/
-- HOL: no direct counterpart; choice of a Grz frame in the interval of models.
theorem Signed.Hintikka.exists_Grz {X : Signed W} (h : X.Hintikka) (hw : ∀ w, w ∈ X.worlds)
    (hG : X.Witnesses grz) (hre : REFLEXIVE X.worlds X.rel) (htr : TRANSITIVE X.worlds X.rel)
    {T : Set Form} (hT : T.Finite) (hbox : ∀ a w, X.neg (.box a) w → a ∈ T) :
    ∃ R' : W → W → Prop, (X.withRel R').Hintikka ∧ GrzFrame ⟨X.worlds, R'⟩ := by
  let step : W → W → Form → Prop := fun x y a =>
    X.rel x y ∧ X.neg (.box a) x ∧ ¬X.neg a x ∧ X.pos (.box (.imp a (.box a))) y ∧ X.neg a y
  let R : W → W → Prop := fun x y => ∃ a, step x y a
  have hwf : WellFounded fun y x => R x y := by
    refine wellFounded_of_tags hT step (fun x y ⟨a, ha⟩ => ⟨a, hbox a x ha.2.1, ha⟩) ?_
    intro f hf i j a hij h1 h2
    have hchain : ∀ k, i + 1 ≤ k → X.rel (f (i + 1)) (f k) := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => exact hre _ (hw _)
      | succ k _ ih =>
          obtain ⟨_, hb, _⟩ := hf k
          exact htr _ _ _ (hw _) (hw _) (hw _) ih hb
    -- After the first use of `□a` the guard makes `a → □a` true for good.
    have himp := h.box_pos _ (hw _) _ h1.2.2.2.1 _ (hw _) (hchain j hij)
    rcases h.imp_pos _ (hw _) _ _ himp with hneg | hpos
    · exact h2.2.2.1 hneg
    · exact h.consistent (hw _) hpos h2.2.1
  refine ⟨fun x y => Relation.ReflTransGen (fun y x => R x y) y x, h.shrink ?_ ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    induction hxy with
    | refl => exact hre _ (hw _)
    | tail _ hb ih => obtain ⟨_, hb, _⟩ := hb; exact htr _ _ _ (hw _) (hw _) (hw _) hb ih
  · intro x hx a ha
    by_cases hax : X.neg a x
    · exact ⟨x, hx, .refl, hax⟩
    · obtain ⟨v, hv, h1, h2, h3⟩ := hG x hx a ha
      exact ⟨v, hv, .single ⟨a, h1, ha, hax, h3 _ (by simp [grz]), h2⟩, h2⟩
  · exact fun x _ => .refl
  · exact fun x y z _ _ _ hxy hyz => hyz.trans hxy
  · refine (wwf_iff_wellFounded_strict _).mpr (Subrelation.wf ?_ hwf.transGen)
    rintro y x ⟨hne, hyx⟩
    exact (Relation.reflTransGen_iff_eq_or_transGen.mp hyx).resolve_left fun e => hne e.symm

/-- The formulas that may occur on the left of a branch in Grz. The guards are
not subformulas of the root, but they only occur on the left. -/
-- HOL: no direct counterpart; formulas allowed on the left in a proof search for Grz.
def grzLeft (Φ : Finset Form) : Set Form :=
  {A | A ∈ Φ ∨ ∃ a, Form.box a ∈ Φ ∧ (A = .imp a (.box a) ∨ A = .box (.imp a (.box a)))}

/-- The polarities of Grz: guards are allowed on the left only. -/
-- HOL: no direct counterpart; polarities of a proof search for Grz.
theorem polar_grz {Φ : Finset Form} (h : RuleClosed Φ) : Polar grz (grzLeft Φ) Φ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ :=
    polar_of_ruleClosed (G := noGuard) h (by simp [noGuard])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro a (ha | ⟨c, _, hc | hc⟩) <;> first | exact h1 a ha | cases hc
  · exact fun a ha => .inl (h2 a ha)
  · rintro a b (ha | ⟨c, _, hc | hc⟩) <;>
      first | exact ⟨.inl (h3 a b ha).1, .inl (h3 a b ha).2⟩ | cases hc
  · exact h4
  · rintro a b (ha | ⟨c, _, hc | hc⟩) <;>
      first | exact ⟨.inl (h5 a b ha).1, .inl (h5 a b ha).2⟩ | cases hc
  · exact h6
  · rintro a b (ha | ⟨c, hcΦ, hc | hc⟩)
    · exact ⟨(h7 a b ha).1, .inl (h7 a b ha).2⟩
    · cases hc; exact ⟨h11 _ hcΦ, .inl hcΦ⟩
    · cases hc
  · exact fun a b ha => ⟨.inl (h8 a b ha).1, (h8 a b ha).2⟩
  · rintro a b (ha | ⟨c, _, hc | hc⟩) <;>
      first | exact ⟨.inl (h9 a b ha).1, .inl (h9 a b ha).2⟩ | cases hc
  · exact fun a b ha => ⟨⟨.inl (h10 a b ha).1.1, .inl (h10 a b ha).1.2⟩, (h10 a b ha).2⟩
  · rintro a (ha | ⟨c, hcΦ, hc | hc⟩)
    · exact .inl (h11 a ha)
    · cases hc
    · cases hc; exact .inr ⟨c, hcΦ, .inl rfl⟩
  · intro a ha
    refine ⟨h11 a ha, fun b hb => ?_⟩
    obtain rfl : b = .box (.imp a (.box a)) := by simpa [grz] using hb
    exact .inr ⟨a, ha, .inr rfl⟩

/-- Soundness and completeness of labelled Grz for reflexive, transitive, weakly
converse well-founded frames. The sequent must have no relational atoms; in
particular, the theorem applies to formulas. -/
-- HOL: no direct counterpart; sequent form of `Grz_formula` in `Systems`.
theorem Grz_iff {s : Sequent} (h0 : s.relations = 0) :
    Derivable calcGrz s ↔ ∀ F : Frame Label, GrzFrame F → s.ValidOn F := by
  constructor
  · intro hd F hF V ρ hρ hc
    exact (respects_KGH (Signed.hintikka_ofModel F V) (hF.witnesses V) hF.holdsIn).not_derivable
      (Signed.realizes_ofModel.mpr ⟨hρ, hc⟩) hd
  · intro hv
    by_contra hs
    obtain ⟨hleft, hright⟩ := within_sequentClosure s
    obtain ⟨X, hw, hH, hG, hT, hr, hN⟩ := exists_limit grz {reflHorn, transHorn} hs
      (polar_grz (ruleClosed_sequentClosure s)) ⟨fun φ hφ => .inl (hleft φ hφ), hright⟩
    obtain ⟨R', hH', hF⟩ := hH.exists_Grz hw hG (horn_refl.mp (hT _ (.inl rfl)))
      (horn_trans.mp (hT _ (.inr rfl))) (finite_boxed (sequentClosure s))
      (fun a w ha => hN _ w ha)
    obtain ⟨h1, h2⟩ := Signed.realizes_ofModel.mp (hH'.realizes_model (ρ := id) (s := s)
      ⟨hr.worlds, by simp [h0], hr.left, hr.right⟩)
    exact hv _ hF _ _ h1 h2

end HOLMS.OpenDerivations
