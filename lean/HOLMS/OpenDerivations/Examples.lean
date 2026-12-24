import HOLMS.OpenDerivations.Systems

/-!
# Examples and sanity checks

The smallest example of the two readings is the derivation of `□p → p`. After
one step it reaches the leaf `0:□p ⇒ 0:p`. In K the candidate of this leaf is
already a countermodel (`leaf_selfRefuting`), hence a countermodel of `□p → p`.
In T the same leaf is derivable (`leaf_derivable_T`).

The remaining examples check that the completeness theorems are not vacuous:
each calculus derives its characteristic axiom and fails to derive some other
one.
-/

namespace HOLMS.OpenDerivations
open HOLMS.Labelled

/-! ## The leaf `0:□p ⇒ 0:p` -/

/-- In K the leaf `0:□p ⇒ 0:p` is refuted by its candidate, which has no edges and
makes `p` false everywhere. -/
-- HOL: no direct counterpart; the leaf of the smallest example, in K.
theorem leaf_selfRefuting (p : String) :
    SelfRefuting ⟨0, {⟨0, .box (.atom p)⟩}, {⟨0, .atom p⟩}⟩ :=
  ⟨by simp, by simp [LFormula.Holds, candidateFrame, Signed.frame, ofSequent, Form.holds],
   by simp [LFormula.Holds, candidateVal, Signed.val, ofSequent, Form.holds]⟩

/-- In T the same leaf is derivable. -/
-- HOL: no direct counterpart; the leaf of the smallest example, in T.
theorem leaf_derivable_T (p : Form) : Derivable T ⟨0, {⟨0, .box p⟩}, {⟨0, p⟩}⟩ := by
  refine T_complete fun F hF V ρ hρ hc => ?_
  exact hc.right ⟨0, p⟩ (by simp) (hc.left ⟨0, .box p⟩ (by simp) _ (hρ 0) (hF _ (hρ 0)))

/-- The open derivation of `□p → p` that stops at that leaf. -/
-- HOL: no direct counterpart; open derivation of the smallest example.
def openTree (p : String) : ProofTree :=
  .node (goal (.imp (.box (.atom p)) (.atom p)))
    ⟨"impRight", [.label 0, .formula (.box (.atom p)), .formula (.atom p)]⟩
    [.node ⟨0, {⟨0, .box (.atom p)⟩}, {⟨0, .atom p⟩}⟩ ⟨"open", []⟩ []]

/-- `openTree` is an open derivation of K. -/
-- HOL: no direct counterpart; correctness of `openTree`.
theorem openTree_valid (p : String) : Labelled.Valid (withOpen K) (openTree p) := by
  have hstep : impRightCalculus "impRight" [.label 0, .formula (.box (.atom p)),
      .formula (.atom p)] [⟨0, {⟨0, .box (.atom p)⟩}, {⟨0, .atom p⟩}⟩]
      (goal (.imp (.box (.atom p)) (.atom p))) :=
    ⟨rfl, .impRight 0 0 0 0 _ _⟩
  refine .node (.inl (propositional_included_standard _ _ _ _
    (Calculus.included_unions_of_mem (by simp) _ _ _ _ hstep))) ?_
  simp only [List.mem_singleton, forall_eq]
  exact .node (.inr ⟨rfl, .intro _⟩) (by simp)

/-- Read as a countermodel, `openTree` refutes `□p → p` in the candidate of its
leaf. -/
-- HOL: labelled analogue of the countermodel for `Box a --> a` in `k_decid.ml`.
example (p : String) :
    let leaf : Sequent := ⟨0, {⟨0, .box (.atom p)⟩}, {⟨0, .atom p⟩}⟩
    (goal (.imp (.box (.atom p)) (.atom p))).Counterexample
      (candidateFrame leaf) (candidateVal leaf) id :=
  root_refuted_of_leaf (openTree_valid p) (by simp [openTree, openLeaves]) (leaf_selfRefuting p)

/-- A leaf need not be saturated: a rule still applies to `⇒ 0:p ∧ q`, but its
candidate, which makes every atom false, is already a countermodel. -/
-- HOL: no direct counterpart; countermodel found before saturation.
example (p q : String) : SelfRefuting (goal (.conj (.atom p) (.atom q))) :=
  ⟨by simp [goal], by simp [goal], by
    simp [goal, LFormula.Holds, candidateVal, Signed.val, ofSequent, Form.holds]⟩

/-! ## GL and Grz -/

/-- Löb's axiom is derivable in GL. -/
-- HOL: labelled analogue of the test of Löb's schema in `gl_decid.ml`.
example (p : Form) : Derivable calcGL (goal (LOB_SCHEMA p)) := by
  rw [GL_formula]
  rintro F ⟨htr, hwf⟩ V w hw hante
  simp only [Form.holds] at hante ⊢
  intro y hy hwy
  induction y using hwf.induction with
  | h y ih => exact hante y hy hwy fun z hz hyz => ih z hyz hz (htr w y z hw hy hz hwy hyz)

/-- `□p → p` is not derivable in GL: take a single irreflexive world. -/
-- HOL: labelled analogue of the countermodel for `Box a --> a` in `gl_decid.ml`.
example : ¬Derivable calcGL (goal (.imp (.box (.atom "p")) (.atom "p"))) := by
  rw [GL_formula]
  intro h
  have := h ⟨{0}, fun _ _ => False⟩ ⟨fun _ _ _ _ _ _ h _ => h, ⟨fun x => ⟨x, fun _ h => h.elim⟩⟩⟩
    (fun _ _ => False) 0 rfl
  simp [Form.holds] at this

/-- `□p → p` is derivable in Grz. -/
-- HOL: labelled analogue of the test of `Box p --> p` in `grz_tests.ml`.
example (p : Form) : Derivable calcGrz (goal (.imp (.box p) p)) := by
  rw [Grz_formula]
  exact fun F hF V w hw h => h w hw (hF.1 w hw)

/-- Löb's axiom is not derivable in Grz: take a single reflexive world. -/
-- HOL: labelled analogue of the rejection of Löb's schema in `grz_tests.ml`.
example : ¬Derivable calcGrz (goal (LOB_SCHEMA (.atom "p"))) := by
  rw [Grz_formula]
  intro h
  have := h ⟨{0}, fun x y => x = y⟩ ⟨fun _ _ => rfl, fun _ _ _ _ _ _ h h' => h.trans h',
    (wwf_iff_wellFounded_strict _).mpr
      ⟨fun x => ⟨x, fun _ h => (h.1 h.2.symm).elim⟩⟩⟩ (fun _ _ => False) 0 rfl
  simp [LOB_SCHEMA, Form.holds] at this

end HOLMS.OpenDerivations
