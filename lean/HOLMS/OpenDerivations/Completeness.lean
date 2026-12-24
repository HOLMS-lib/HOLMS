import HOLMS.LabelledKCompleteness
import HOLMS.OpenDerivations.Branch
import HOLMS.OpenDerivations.Readings

/-!
# Completeness of the labelled calculi K, T, and B

Completeness is the existence of a structure that respects the rules: if a
sequent is not derivable, the limit of a fair branch realizes it, satisfies the
Hintikka clauses, and has been through all the extra moves
(`exists_respecting`). K has no extra moves, T adds loops, B adds loops and
reversed edges. The results concern arbitrary labelled sequents, relational
atoms included. The method is that of Negri, *Kripke completeness revisited*
(2009), Theorem 5.4.

`derivable_K_iff_no_respecting` states the outcome without Kripke models, and
`exists_KHintikka` is the saturation lemma that
`HOLMS.LabelledKCompleteness` leaves as remaining work, in the form stated
there.

This module is a Lean-specific development with no direct counterpart in HOL
Light, where completeness is proved for the axiomatic calculi.
-/

namespace HOLMS.OpenDerivations
open HOLMS.Labelled

/-- An underivable sequent is realized, each label denoting itself, by the
limit of a fair branch. This holds for any calculus that extends K by moves
that only add items. -/
-- HOL: no direct counterpart; common core of the completeness proofs without guards.
theorem exists_respecting {C : Calculus} [HasCore C] {E : Type} [Countable E]
    (X : ExtraMoves C E) {s : Sequent} (hs : ¬Derivable C s) :
    ∃ f, FairBranch noGuard X f ∧ (limit f).Hintikka ∧ (limit f).Realizes id s :=
  let ⟨f, h0, hf⟩ := exists_fairBranch GuardedReduction.back_of_noGuard X hs
  ⟨f, hf, hf.hintikka, limit_realizes h0⟩

/-! ## Extra moves -/

/-- K has no extra moves. -/
-- HOL: no direct counterpart; relational moves for K: none.
def extraK : ExtraMoves K Empty where
  move e := e.elim
  cover e := e.elim
  keeps e := e.elim

/-- The extra moves of T add a loop at each label. -/
-- HOL: no direct counterpart; relational moves for T.
def extraT {C : Calculus} [HasRefl C] : ExtraMoves C Label where
  move x s := {⟨⟨x, x⟩ ::ₘ s.relations, s.left, s.right⟩}
  cover x s := .step ⟨⟨"refl", [.label x]⟩, HasRefl.admitted ⟨rfl, .refl _ _ _ x⟩⟩
    fun p hp => .hole (by simpa using hp)
  keeps := by
    rintro x s p rfl o ho
    cases o <;> simp_all [Has]

open Classical in
/-- The extra moves of B add a loop at each label, and reverse each edge that is
already present. -/
-- HOL: no direct counterpart; relational moves for B.
noncomputable def extraB : ExtraMoves B (Label ⊕ (Label × Label)) where
  move
    | .inl x, s => {⟨⟨x, x⟩ ::ₘ s.relations, s.left, s.right⟩}
    | .inr (x, y), s =>
        if (⟨x, y⟩ : RelAtom) ∈ s.relations then
          {⟨⟨y, x⟩ ::ₘ s.relations, s.left, s.right⟩} else {s}
  cover := by
    rintro (x | ⟨x, y⟩) s
    · exact (extraT (C := B)).cover x s
    · by_cases h : (⟨x, y⟩ : RelAtom) ∈ s.relations
      · obtain ⟨r, hr⟩ := Multiset.exists_cons_of_mem h
        obtain ⟨_, g, d⟩ := s
        obtain rfl := hr
        exact .step ⟨⟨"symm", [.label x, .label y]⟩, HasSymm.admitted ⟨rfl, .symm r g d x y⟩⟩
          fun p hp => .hole (by simpa using hp)
      · exact .hole (by simp [h])
  keeps := by
    rintro (x | ⟨x, y⟩) s p hp o ho
    · exact (extraT (C := B)).keeps x s p hp o ho
    · simp only at hp
      split at hp <;> obtain rfl := hp
      · cases o <;> simp_all [Has]
      · exact ho

/-! ## Completeness theorems -/

/-- Completeness of labelled K. -/
-- HOL: no direct counterpart; completeness half of `K_iff`.
theorem K_complete {s : Sequent} (h : ∀ F : Frame Label, s.ValidOn F) : Derivable K s := by
  by_contra hs
  obtain ⟨f, _, hH, hr⟩ := exists_respecting extraK hs
  obtain ⟨h1, h2⟩ := Signed.realizes_ofModel.mp (hH.realizes_model hr)
  exact h _ _ _ h1 h2

/-- Soundness and completeness of labelled K. -/
-- HOL: no direct counterpart; sequent form of `K_formula` in `Systems`.
theorem K_iff {s : Sequent} : Derivable K s ↔ ∀ F : Frame Label, s.ValidOn F :=
  ⟨fun h _ => K_derivable_sound h, K_complete⟩

/-- Completeness of labelled T for reflexive frames. -/
-- HOL: no direct counterpart; completeness of `T`, defined in `HOLMS.LabelledT`.
theorem T_complete {s : Sequent}
    (h : ∀ F : Frame Label, REFLEXIVE F.worlds F.rel → s.ValidOn F) : Derivable T s := by
  by_contra hs
  obtain ⟨f, hf, hH, hr⟩ := exists_respecting (extraT (C := T)) hs
  obtain ⟨h1, h2⟩ := Signed.realizes_ofModel.mp (hH.realizes_model hr)
  refine h _ (fun x _ => ?_) _ _ h1 h2
  obtain ⟨m, _, hm⟩ := hf.extra x 0
  exact ⟨m + 1, by rw [Set.mem_singleton_iff.mp hm]; simp [Has]⟩

/-- Completeness of labelled B for reflexive symmetric frames. -/
-- HOL: no direct counterpart; completeness of `B`, defined in `HOLMS.LabelledB`.
theorem B_complete {s : Sequent}
    (h : ∀ F : Frame Label, REFLEXIVE F.worlds F.rel → SYMMETRIC F.worlds F.rel →
      s.ValidOn F) : Derivable B s := by
  by_contra hs
  obtain ⟨f, hf, hH, hr⟩ := exists_respecting extraB hs
  obtain ⟨h1, h2⟩ := Signed.realizes_ofModel.mp (hH.realizes_model hr)
  refine h _ (fun x _ => ?_) (fun x y _ _ => ?_) _ _ h1 h2
  · obtain ⟨m, _, hm⟩ := hf.extra (.inl x) 0
    exact ⟨m + 1, by rw [Set.mem_singleton_iff.mp hm]; simp [Has]⟩
  · rintro ⟨n, hn⟩
    obtain ⟨m, hm, hmem⟩ := hf.extra (.inr (x, y)) n
    have hin : (⟨x, y⟩ : RelAtom) ∈ (f m).relations := hf.stays (consumed_ne_rel _) hn hm
    simp only [extraB, hin, ite_true, Set.mem_singleton_iff] at hmem
    exact ⟨m + 1, by rw [hmem]; simp [Has]⟩

/-- A sequent is derivable in K iff no structure respecting the rules of K
realizes it. No Kripke model is mentioned. -/
-- HOL: no direct counterpart; completeness without mention of Kripke models.
theorem derivable_K_iff_no_respecting {s : Sequent} :
    Derivable K s ↔ ¬∃ X : Signed Label, X.Respects K ∧ ∃ ρ, X.Realizes ρ s := by
  constructor
  · rintro h ⟨X, hX, ρ, hρ⟩
    exact hX.not_derivable hρ h
  · intro h
    by_contra hs
    obtain ⟨f, _, hH, hr⟩ := exists_respecting extraK hs
    exact h ⟨limit f, hH.respects_K, id, hr⟩

/-- Every underivable sequent is contained in a Hintikka branch. This is the
statement announced at the end of `HOLMS.LabelledKCompleteness`. -/
-- HOL: no direct counterpart; saturation lemma for `KHintikka`.
theorem exists_KHintikka {s : Sequent} (hs : ¬Derivable K s) :
    ∃ branch : KHintikka, branch.Contains s := by
  obtain ⟨f, _, h, hr⟩ := exists_respecting extraK hs
  refine ⟨{
    relations := {a | (limit f).rel a.source a.target}
    left := {φ | (limit f).pos φ.formula φ.label}
    right := {φ | (limit f).neg φ.formula φ.label}
    atom_consistent := fun x => h.atom x trivial
    falsum_not_left := fun x => h.falsum x trivial
    verum_not_right := fun x => h.verum x trivial
    neg_left := fun x => h.neg_pos x trivial
    neg_right := fun x => h.neg_neg x trivial
    conj_left := fun x => h.conj_pos x trivial
    conj_right := fun x => h.conj_neg x trivial
    disj_left := fun x => h.disj_pos x trivial
    disj_right := fun x => h.disj_neg x trivial
    imp_left := fun x => h.imp_pos x trivial
    imp_right := fun x => h.imp_neg x trivial
    iff_left := fun x => h.iff_pos x trivial
    iff_right := fun x => h.iff_neg x trivial
    box_left := fun x y a hx hxy => h.box_pos x trivial a hx y trivial hxy
    box_right := fun x a hx =>
      let ⟨y, _, h1, h2⟩ := h.box_neg x trivial a hx; ⟨y, h1, h2⟩ },
    ⟨hr.rel, hr.left, hr.right⟩⟩

end HOLMS.OpenDerivations
