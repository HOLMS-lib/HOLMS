import HOLMS.OpenDerivations.GL
import HOLMS.OpenDerivations.Grz
import HOLMS.OpenDerivations.Serial

/-!
# Ten modal systems

Soundness and completeness of the labelled calculi of this folder, stated for
formulas in terms of `Form.holdsIn`. The systems are K, T, D, K4, KB, B, S4, S5,
GL, and Grz. Other systems given by Horn frame conditions, such as K45 and KB5,
are further instances of `KH_iff`.

These theorems are analogues of the HOL Light theorems named `*_COMPLETENESS_THM`
and differ from them in two respects.

* The calculi are labelled sequent calculi. No link with the axiomatic calculi
  is proved here.
* In HOL Light, validity in the *finite* frames of the class is enough. Here
  validity is required in all the frames of the class on natural numbers.

`FiniteFrames` removes the second difference for K, T, K4, S4, GL, and Grz, and the
first one for K and T.
-/

namespace HOLMS.OpenDerivations
open HOLMS.Labelled

/-- The sequent `⇒ 0:A`, whose derivability means derivability of `A`. -/
-- HOL: no direct labelled counterpart; sequent form of a formula.
def goal (A : Form) : Sequent := ⟨0, 0, {⟨0, A⟩}⟩

/-- Validity of the goal sequent is validity of the formula. -/
-- HOL: no direct labelled counterpart; relates sequent validity to `holds_in`.
theorem validOn_goal {W : Type*} {F : Frame W} {A : Form} :
    (goal A).ValidOn F ↔ Form.holdsIn F A := by
  constructor
  · intro h V w hw
    by_contra hA
    exact h V (fun _ => w) (fun _ => hw)
      ⟨by simp [goal], by simp [goal], by simpa [goal, LFormula.Holds] using hA⟩
  · exact fun h V ρ hρ hc => hc.right ⟨0, A⟩ (by simp [goal]) (h V _ (hρ 0))

/-- K and all frames. -/
-- HOL: labelled analogue of `K_COMPLETENESS_THM` (`k_completeness.ml`).
theorem K_formula (A : Form) :
    Derivable K (goal A) ↔ ∀ F : Frame Label, Form.holdsIn F A := by
  simp only [K_iff, validOn_goal]

/-- D and serial frames. -/
-- HOL: labelled analogue of `D_COMPLETENESS_THM` (`d_completeness.ml`).
theorem D_formula (A : Form) :
    Derivable calcD (goal A) ↔
      ∀ F : Frame Label, SERIAL F.worlds F.rel → Form.holdsIn F A := by
  simp only [D_iff, validOn_goal]

/-- T and reflexive frames. -/
-- HOL: labelled analogue of `T_COMPLETENESS_THM` (`t_completeness.ml`).
theorem T_formula (A : Form) :
    Derivable (KH {reflHorn}) (goal A) ↔
      ∀ F : Frame Label, REFLEXIVE F.worlds F.rel → Form.holdsIn F A := by
  simp only [KH_iff, validOn_goal, Set.mem_singleton_iff, forall_eq, horn_refl]

/-- K4 and transitive frames. -/
-- HOL: labelled analogue of `K4_COMPLETENESS_THM` (`k4_completeness.ml`).
theorem K4_formula (A : Form) :
    Derivable (KH {transHorn}) (goal A) ↔
      ∀ F : Frame Label, TRANSITIVE F.worlds F.rel → Form.holdsIn F A := by
  simp only [KH_iff, validOn_goal, Set.mem_singleton_iff, forall_eq, horn_trans]

/-- KB and symmetric frames. -/
-- HOL: labelled analogue of `KB_COMPLETENESS_THM` (`kb_completeness.ml`).
theorem KB_formula (A : Form) :
    Derivable (KH {symmHorn}) (goal A) ↔
      ∀ F : Frame Label, SYMMETRIC F.worlds F.rel → Form.holdsIn F A := by
  simp only [KH_iff, validOn_goal, Set.mem_singleton_iff, forall_eq, horn_symm]

/-- B and reflexive symmetric frames. -/
-- HOL: labelled analogue of `B_COMPLETENESS_THM` (`b_completeness.ml`).
theorem B_formula (A : Form) :
    Derivable (KH {reflHorn, symmHorn}) (goal A) ↔
      ∀ F : Frame Label, REFLEXIVE F.worlds F.rel → SYMMETRIC F.worlds F.rel →
        Form.holdsIn F A := by
  simp only [KH_iff, validOn_goal, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
    forall_eq, horn_refl, horn_symm, and_imp]

/-- S4 and reflexive transitive frames. -/
-- HOL: labelled analogue of `S4_COMPLETENESS_THM` (`s4_completeness.ml`).
theorem S4_formula (A : Form) :
    Derivable (KH {reflHorn, transHorn}) (goal A) ↔
      ∀ F : Frame Label, REFLEXIVE F.worlds F.rel → TRANSITIVE F.worlds F.rel →
        Form.holdsIn F A := by
  simp only [KH_iff, validOn_goal, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
    forall_eq, horn_refl, horn_trans, and_imp]

/-- S5 and reflexive euclidean frames. -/
-- HOL: labelled analogue of `S5_COMPLETENESS_THM` (`s5_completeness.ml`).
theorem S5_formula (A : Form) :
    Derivable (KH {reflHorn, euclHorn}) (goal A) ↔
      ∀ F : Frame Label, REFLEXIVE F.worlds F.rel → EUCLIDEAN F.worlds F.rel →
        Form.holdsIn F A := by
  simp only [KH_iff, validOn_goal, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
    forall_eq, horn_refl, horn_eucl, and_imp]

/-- GL and transitive converse well-founded frames. -/
-- HOL: labelled analogue of `GL_COMPLETENESS_THM` (`gl_completeness.ml`).
theorem GL_formula (A : Form) :
    Derivable calcGL (goal A) ↔ ∀ F : Frame Label, GLFrame F → Form.holdsIn F A := by
  rw [GL_iff rfl]
  simp only [validOn_goal]

/-- Grz and reflexive, transitive, weakly converse well-founded frames. -/
-- HOL: labelled analogue of `S4GRZ_COMPLETENESS_THM` (`grz_modular.ml`).
theorem Grz_formula (A : Form) :
    Derivable calcGrz (goal A) ↔ ∀ F : Frame Label, GrzFrame F → Form.holdsIn F A := by
  rw [Grz_iff rfl]
  simp only [validOn_goal]

end HOLMS.OpenDerivations
