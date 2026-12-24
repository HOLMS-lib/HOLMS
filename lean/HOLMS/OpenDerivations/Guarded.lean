import HOLMS.OpenDerivations.Horn
import HOLMS.OpenDerivations.Interval
import HOLMS.OpenDerivations.Uniform

/-!
# Calculi with a guarded box-right rule

`KGH G H` consists of the propositional rules, box-left, the box-right rule with
guard `G`, and the rules of a set `H` of Horn clauses. GL and Grz are instances.

* `two_readings_KGH`: the two readings of open derivations hold for all these
  calculi, in every model that satisfies the clauses and in which each false box
  has a witness satisfying the guard.
* `exists_limit`: an underivable sequent is realized by a structure that
  satisfies the Hintikka clauses, the guards, and the clauses.

The frame classes of GL and Grz are not defined by Horn clauses, and the
relation recorded on the branch need not belong to them: for Grz, every fair
branch starting from `0:□¬□p ⇒` contains an infinite chain. The modules `GL` and
`Grz` therefore choose another relation in the interval of models of the limit
(see `Interval`). To see that the chosen relation has no infinite chain, one
needs to know that finitely many boxes occur on the right of the branch; this is
the purpose of the condition on polarities (`Polar`) in `exists_limit`.

This module is a Lean-specific development with no direct counterpart in HOL
Light. The rule `GuardStep` is the explicit form of the step that
`MATCH_BOX_RIGHT_MODIFIED_TAC` (`gl_decid.ml`) makes for GL.
-/

namespace HOLMS.OpenDerivations
open HOLMS.Labelled

variable {W : Type*}

/-! ## The calculi -/

/-- The box-right rule with guard `G`: from `xRy, y:G(A), Γ ⇒ Δ, y:A`, where `y` is
fresh, infer `Γ ⇒ Δ, x:□A`. -/
-- HOL: no direct counterpart; for GL, the step of `MATCH_BOX_RIGHT_MODIFIED_TAC` (`gl_decid.ml`).
inductive GuardStep (G : Guard) : List RuleArgument → List Sequent → Sequent → Prop
  -- HOL: no direct counterpart; fresh successor carrying the guard.
  | intro (r g d) (x y : Label) (a : Form)
      (fresh : y ∉ (Sequent.mk r g (⟨x, .box a⟩ ::ₘ d)).labels) :
      GuardStep G [.label x, .label y, .formula a]
        [⟨⟨x, y⟩ ::ₘ r, guardAt G y a + g, ⟨y, a⟩ ::ₘ d⟩] ⟨r, g, ⟨x, .box a⟩ ::ₘ d⟩

/-- The rule family of the guarded box-right rule. -/
-- HOL: no direct counterpart; singleton packaging of `GuardStep`.
def guardCalculus (G : Guard) : Calculus := Calculus.singleton "boxRight" (GuardStep G)

/-- Propositional rules, box-left, box-right with guard `G`, and the rules of the
clauses in `H`. -/
-- HOL: no direct counterpart; labelled calculi with a guard and a set of Horn clauses.
def KGH (G : Guard) (H : Set Horn) : Calculus :=
  Calculus.unions [propositionalCalculus, boxLeftCalculus, guardCalculus G, hornCalculus H]

/-- The rules of the clauses are part of the calculus. -/
-- HOL: no direct counterpart; availability of the relational rules in `KGH`.
theorem hornCalculus_included_KGH {G : Guard} {H : Set Horn} :
    (hornCalculus H).Included (KGH G H) :=
  Calculus.included_unions_of_mem (by simp)

/-! ## The two readings -/

/-- A structure in which false boxes have witnesses satisfying the guard
respects the guarded box-right rule. -/
-- HOL: no direct counterpart; soundness of the guarded box-right rule.
theorem Signed.respects_guard {X : Signed W} {G : Guard} (h : X.Witnesses G) :
    X.Respects (guardCalculus G) := by
  refine respects_singleton.mpr ?_
  rintro _ _ _ ⟨r, g, d, x, y, a, fresh⟩ ρ hρ
  obtain ⟨v, hv, hxv, hav, hG⟩ := h _ (hρ.worlds x) a (hρ.right ⟨x, .box a⟩ (by simp))
  obtain ⟨hupd, hw', hr', hl', hd'⟩ := hρ.update fresh hv
  have hx : Function.update ρ y v x = ρ x := hupd x (by simp [Sequent.labels])
  refine ⟨_, List.mem_singleton.mpr rfl, Function.update ρ y v, hupd, hw', ?_, ?_, ?_⟩
  · intro e he
    rcases Multiset.mem_cons.mp he with rfl | he
    · simpa [hx] using hxv
    · exact hr' e he
  · intro φ hφ
    rcases Multiset.mem_add.mp hφ with hφ | hφ
    · obtain ⟨hlab, hform⟩ := mem_guardAt.mp hφ
      rw [hlab]; simpa using hG _ hform
    · exact hl' φ hφ
  · intro φ hφ
    rcases Multiset.mem_cons.mp hφ with rfl | hφ
    · simpa using hav
    · exact hd' φ (by simp [hφ])

/-- What a structure needs in order to respect all the rules of `KGH G H`. -/
-- HOL: no direct counterpart; compositional respect for the rules of `KGH`.
theorem respects_KGH {X : Signed W} {G : Guard} {H : Set Horn} (h : X.Hintikka)
    (hG : X.Witnesses G) (hH : ∀ h ∈ H, h.HoldsIn X.worlds X.rel) :
    X.Respects (KGH G H) := by
  refine Signed.respects_unions.mpr ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨h.respects_K.mono propositional_included_standard,
    h.respects_K.mono boxLeft_included_standard, Signed.respects_guard hG, respects_horn hH⟩

/-- All the rules of `KGH G H` are invertible in every Kripke model, whatever the
guard and the clauses. -/
-- HOL: no direct counterpart; invertibility of the rules of `KGH` in Kripke models.
theorem ofModel_reflects_KGH (F : Frame W) (V : Valuation W) (G : Guard) (H : Set Horn) :
    (Signed.ofModel F V).Reflects (KGH G H) := by
  refine Signed.reflects_unions ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨(Signed.ofModel_reflects_K F V).mono propositional_included_standard,
    (Signed.ofModel_reflects_K F V).mono boxLeft_included_standard,
    Signed.reflects_singleton ?_, reflects_horn _ H⟩
  rintro _ _ _ ⟨r, g, d, x, y, a, fresh⟩ p hp ρ h
  obtain rfl := List.mem_singleton.mp hp
  refine ⟨h.worlds, fun e he => h.rel e (by simp [he]),
    fun φ hφ => h.left φ (Multiset.mem_add.mpr (.inr hφ)), fun φ hφ => ?_⟩
  rcases Multiset.mem_cons.mp hφ with rfl | hφ
  · exact fun hb => h.right ⟨y, a⟩ (by simp) (hb _ (h.worlds y) (h.rel ⟨x, y⟩ (by simp)))
  · exact h.right φ (by simp [hφ])

/-- The two readings for any guard and any set of clauses. -/
-- HOL: no direct counterpart; the two readings for `KGH`.
theorem two_readings_KGH {G : Guard} {H : Set Horn} {t : ProofTree}
    (ht : Labelled.Valid (withOpen (KGH G H)) t) (F : Frame W) (V : Valuation W)
    (hG : (Signed.ofModel F V).Witnesses G) (hH : ∀ h ∈ H, h.HoldsIn F.worlds F.rel) :
    Refuted F V t.conclusion ↔ ∃ L ∈ openLeaves t, Refuted F V L :=
  two_readings (respects_KGH (Signed.hintikka_ofModel F V) hG hH)
    (ofModel_reflects_KGH F V G H) ht

/-! ## Polarities -/

/-- `P` and `N` are closed under what the rules put on the left and on the right,
respectively, starting from formulas of `P` on the left and of `N` on the right. -/
-- HOL: no direct counterpart; bounds for the formulas on each side of a branch.
structure Polar (G : Guard) (P N : Set Form) : Prop where
  /-- Negation on the left. -/
  -- HOL: no direct counterpart; closure under the left rule for negation.
  negP : ∀ a, .neg a ∈ P → a ∈ N
  /-- Negation on the right. -/
  -- HOL: no direct counterpart; closure under the right rule for negation.
  negN : ∀ a, .neg a ∈ N → a ∈ P
  /-- Conjunction on the left. -/
  -- HOL: no direct counterpart; closure under the left rule for conjunction.
  conjP : ∀ a b, .conj a b ∈ P → a ∈ P ∧ b ∈ P
  /-- Conjunction on the right. -/
  -- HOL: no direct counterpart; closure under the right rule for conjunction.
  conjN : ∀ a b, .conj a b ∈ N → a ∈ N ∧ b ∈ N
  /-- Disjunction on the left. -/
  -- HOL: no direct counterpart; closure under the left rule for disjunction.
  disjP : ∀ a b, .disj a b ∈ P → a ∈ P ∧ b ∈ P
  /-- Disjunction on the right. -/
  -- HOL: no direct counterpart; closure under the right rule for disjunction.
  disjN : ∀ a b, .disj a b ∈ N → a ∈ N ∧ b ∈ N
  /-- Implication on the left. -/
  -- HOL: no direct counterpart; closure under the left rule for implication.
  impP : ∀ a b, .imp a b ∈ P → a ∈ N ∧ b ∈ P
  /-- Implication on the right. -/
  -- HOL: no direct counterpart; closure under the right rule for implication.
  impN : ∀ a b, .imp a b ∈ N → a ∈ P ∧ b ∈ N
  /-- Biconditional on the left. -/
  -- HOL: no direct counterpart; closure under the left rule for the biconditional.
  iffP : ∀ a b, .iff a b ∈ P → .imp a b ∈ P ∧ .imp b a ∈ P
  /-- Biconditional on the right. -/
  -- HOL: no direct counterpart; closure under the right rule for the biconditional.
  iffN : ∀ a b, .iff a b ∈ N → (a ∈ P ∧ b ∈ P) ∧ a ∈ N ∧ b ∈ N
  /-- Box on the left. -/
  -- HOL: no direct counterpart; closure under the left rule for box.
  boxP : ∀ a, .box a ∈ P → a ∈ P
  /-- Box on the right, with the guard. -/
  -- HOL: no direct counterpart; closure under the guarded right rule for box.
  boxN : ∀ a, .box a ∈ N → a ∈ N ∧ ∀ b ∈ G a, b ∈ P

/-- A rule-closed set containing the guards of its boxes serves both sides. -/
-- HOL: no direct counterpart; polarities when the guards are subformulas, as in GL.
theorem polar_of_ruleClosed {G : Guard} {Φ : Finset Form} (h : RuleClosed Φ)
    (hG : ∀ a, .box a ∈ Φ → ∀ b ∈ G a, b ∈ Φ) : Polar G Φ Φ where
  negP a ha := by simpa [pieces] using (h (true, .neg a) ha).1
  negN a ha := by simpa [pieces] using (h (false, .neg a) ha).1
  conjP a b ha := by simpa [pieces] using (h (true, .conj a b) ha).1
  conjN a b ha := by simpa [pieces] using (h (false, .conj a b) ha).1
  disjP a b ha := by simpa [pieces] using (h (true, .disj a b) ha).1
  disjN a b ha := by simpa [pieces] using (h (false, .disj a b) ha).1
  impP a b ha := by simpa [pieces] using (h (true, .imp a b) ha).1
  impN a b ha := by simpa [pieces, and_comm] using (h (false, .imp a b) ha).1
  iffP a b ha := by simpa [pieces] using (h (true, .iff a b) ha).1
  iffN a b ha := by
    have := (h (false, .iff a b) ha).1
    simp only [pieces, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at this
    exact ⟨⟨this.1.1, this.2.1⟩, this.2.2, this.1.2⟩
  boxP a ha := (h (true, .box a) ha).2 a rfl
  boxN a ha := ⟨(h (false, .box a) ha).2 a rfl, hG a ha⟩

/-- The left formulas of the sequent are in `P`, the right ones in `N`. -/
-- HOL: no direct counterpart; sequents that obey given polarities.
def Within (P N : Set Form) (s : Sequent) : Prop :=
  (∀ φ ∈ s.left, φ.formula ∈ P) ∧ ∀ φ ∈ s.right, φ.formula ∈ N

/-- A sequent lies within its closure. -/
-- HOL: no direct counterpart; polarities at the root of a proof search.
theorem within_sequentClosure (s : Sequent) :
    Within (sequentClosure s) (sequentClosure s) s :=
  ⟨fun _ hφ => mem_sequentClosure_left hφ, fun _ hφ => mem_sequentClosure_right hφ⟩

/-- Reductions preserve polarities. -/
-- HOL: no direct counterpart; invariance of the polarities along a proof search.
theorem GuardedReduction.within {G : Guard} {P N : Set Form} (hPN : Polar G P N) {t s ps p}
    (h : GuardedReduction G t s ps) (hp : p ∈ ps) (hs : Within P N s) : Within P N p := by
  cases h with
  | guard r g d x y a _ =>
      obtain rfl := List.mem_singleton.mp hp
      obtain ⟨hl, hr⟩ := hs
      have hbox := hPN.boxN a (hr ⟨x, .box a⟩ (by simp))
      refine ⟨fun φ hφ => ?_, fun φ hφ => ?_⟩
      · rcases Multiset.mem_add.mp hφ with hφ | hφ
        · exact hbox.2 _ (mem_guardAt.mp hφ).2
        · exact hl φ hφ
      · rcases Multiset.mem_cons.mp hφ with rfl | hφ
        · exact hbox.1
        · exact hr φ (by simp [hφ])
  | base h _ =>
      have := hPN.negP; have := hPN.negN; have := hPN.conjP; have := hPN.conjN
      have := hPN.disjP; have := hPN.disjN; have := hPN.impP; have := hPN.impN
      have := hPN.iffP; have := hPN.iffN; have := hPN.boxP
      cases h <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hp <;>
        (try rcases hp with rfl | rfl) <;>
        simp only [Within, Multiset.mem_cons, forall_eq_or_imp] at hs ⊢ <;> grind

/-! ## Underivable sequents -/

/-- Every guarded reduction is a step of `KGH G H`. -/
-- HOL: no direct counterpart; the guarded search steps are steps of `KGH`.
theorem GuardedReduction.back_KGH {G : Guard} {H : Set Horn} {t s ps}
    (h : GuardedReduction G t s ps) : back (KGH G H) s ps := by
  have core : ∀ {n σ args}, Calculus.singleton n σ ∈
      [identityCalculus, falsumLeftCalculus, verumRightCalculus, verumLeftCalculus,
       falsumRightCalculus, negLeftCalculus, negRightCalculus, conjLeftCalculus,
       conjRightCalculus, disjLeftCalculus, disjRightCalculus, impLeftCalculus,
       impRightCalculus, iffLeftCalculus, iffRightCalculus] →
      σ args ps s → back (KGH G H) s ps := fun {n _ args} hm hs =>
    ⟨⟨n, args⟩, .inl (Calculus.included_unions_of_mem hm _ _ _ _ ⟨rfl, hs⟩)⟩
  cases h with
  | guard r g d x y a fresh =>
      exact ⟨⟨"boxRight", _⟩, .inr (.inr (.inl ⟨rfl, .intro r g d x y a fresh⟩))⟩
  | base h ht =>
      cases h with
      | identity r g d x a =>
          exact core (n := "identity") (by simp) (IdentityStep.identity r g d x a)
      | falsumLeft r g d x =>
          exact core (n := "falsumLeft") (by simp) (FalsumLeftStep.falsumLeft r g d x)
      | verumRight r g d x =>
          exact core (n := "verumRight") (by simp) (VerumRightStep.verumRight r g d x)
      | verumLeft r g d x =>
          exact core (n := "verumLeft") (by simp) (VerumLeftStep.verumLeft r g d x)
      | falsumRight r g d x =>
          exact core (n := "falsumRight") (by simp) (FalsumRightStep.falsumRight r g d x)
      | negLeft r g d x a =>
          exact core (n := "negLeft") (by simp) (NegLeftStep.negLeft r g d x a)
      | negRight r g d x a =>
          exact core (n := "negRight") (by simp) (NegRightStep.negRight r g d x a)
      | conjLeft r g d x a b =>
          exact core (n := "conjLeft") (by simp) (ConjLeftStep.conjLeft r g d x a b)
      | conjRight r g d x a b =>
          exact core (n := "conjRight") (by simp) (ConjRightStep.conjRight r g d x a b)
      | disjLeft r g d x a b =>
          exact core (n := "disjLeft") (by simp) (DisjLeftStep.disjLeft r g d x a b)
      | disjRight r g d x a b =>
          exact core (n := "disjRight") (by simp) (DisjRightStep.disjRight r g d x a b)
      | impLeft r g d x a b =>
          exact core (n := "impLeft") (by simp) (ImpLeftStep.impLeft r g d x a b)
      | impRight r g d x a b =>
          exact core (n := "impRight") (by simp) (ImpRightStep.impRight r g d x a b)
      | iffLeft r g d x a b =>
          exact core (n := "iffLeft") (by simp) (IffLeftStep.iffLeft r g d x a b)
      | iffRight r g d x a b =>
          exact core (n := "iffRight") (by simp) (IffRightStep.iffRight r g d x a b)
      | boxLeft r g d x y a =>
          exact ⟨⟨"boxLeft", _⟩, .inr (.inl ⟨rfl, .boxLeft r g d x y a⟩)⟩
      | boxRight r g d x y a _ => exact (ht x a rfl).elim

/-- An underivable sequent is realized by a structure that respects the rules of
`KGH G H` and marks false only formulas of the prescribed set `N`. -/
-- HOL: no direct counterpart; common core of the completeness proofs for GL and Grz.
theorem exists_limit (G : Guard) (H : Set Horn) {s : Sequent}
    (hs : ¬Derivable (KGH G H) s) {P N : Set Form} (hPN : Polar G P N) (hsPN : Within P N s) :
    ∃ X : Signed Label, (∀ w, w ∈ X.worlds) ∧ X.Hintikka ∧ X.Witnesses G ∧
      (∀ h ∈ H, h.HoldsIn X.worlds X.rel) ∧ X.Realizes id s ∧
      ∀ a w, X.neg a w → a ∈ N := by
  obtain ⟨f, h0, hf⟩ := exists_fairBranch GuardedReduction.back_KGH
    (extraHorn H (hornCalculus_included_KGH (G := G))) hs
  have hin : ∀ n, Within P N (f n) := by
    intro n
    induction n with
    | zero => exact h0 ▸ hsPN
    | succ n ih =>
        rcases hf.next n with ⟨t, ps, hps, hmem⟩ | heq | ⟨e, he⟩
        · exact hps.within hPN hmem ih
        · exact heq ▸ ih
        · obtain ⟨h1, h2⟩ := extraHorn_formulas he
          exact ⟨h1 ▸ ih.1, h2 ▸ ih.2⟩
  exact ⟨limit f, fun _ => trivial, hf.hintikka, hf.witnesses, hf.holdsIn, limit_realizes h0,
    fun a w ⟨n, hn⟩ => (hin n).2 _ hn⟩

end HOLMS.OpenDerivations
