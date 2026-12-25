import HOLMS.OpenDerivations.FiniteFrames

/-!
# Examples and sanity checks

The smallest example of the two readings is the derivation of `□p → p`. After
one step it reaches the leaf `0:□p ⇒ 0:p`. In K the candidate of this leaf is
already a countermodel (`leaf_selfRefuting`), hence a countermodel of `□p → p`.
In T the same leaf is derivable (`leaf_derivable_T`).

Two examples show the candidates of `Finished`, whose relation is computed from
what the labels know.

* `lobLeaf`: in K4 the recorded edges do not give a countermodel of Löb's axiom.
  The candidate adds a loop, and does.
* `clusterOrChain`: the same leaf, with the same recorded edges, has a cluster of
  two worlds as candidate in S4, and a chain of two worlds in Grz.

The remaining examples check that the completeness theorems are not vacuous:
each calculus derives its characteristic axiom and fails to derive some other
one. They also show that adding edges is unavoidable: no leaf of K4 refutes Löb's
axiom with the recorded edges alone, and no leaf of S4 the axiom of Grz. The last
example shows that for GL a restriction on the edges of the sequent is necessary.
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

/-! ## Candidates with more edges than the leaf -/

/-- To find the candidate of a leaf, it is enough to compare its labels. -/
-- HOL: no direct counterpart; computation of a candidate frame.
theorem candidate_eq {m : Mode} {L : Sequent} {n : ℕ} {R : Label → Label → Prop}
    (hn : L.fresh = n) (hR : ∀ x y, R x y → x < n ∧ y < n)
    (h : ∀ x < n, ∀ y < n, ((supported L).Informed m x y ↔ R x y)) :
    m.candidate L = ⟨{x | x < n}, R⟩ := by
  subst hn
  simp only [Mode.candidate, Frame.mk.injEq, true_and]
  funext x y
  exact propext ⟨fun ⟨hx, hy, hxy⟩ => (h x hx y hy).mp hxy,
    fun hxy => ⟨(hR x y hxy).1, (hR x y hxy).2, (h x (hR x y hxy).1 y (hR x y hxy).2).mpr hxy⟩⟩

/-- An open derivation that starts with a rule with one premise. -/
-- HOL: no direct counterpart; `Cover.step` for a single premise.
theorem Cover.single {C : Calculus} {U : Set Sequent} {s p : Sequent} (h : back C s [p])
    (kid : Cover (back C) U p) : Cover (back C) U s :=
  .step h (by simpa using kid)

/-- The leaf `0R1, 0:□(□p → p) ⇒ 1:□p, 1:p`. -/
-- HOL: no direct counterpart; open leaf of a derivation of Löb's axiom in K4.
def lobLeaf (p : String) : Sequent :=
  ⟨{⟨0, 1⟩}, {⟨0, .box (.imp (.box (.atom p)) (.atom p))⟩}, {⟨1, .box (.atom p)⟩, ⟨1, .atom p⟩}⟩

/-- In K4 there is an open derivation of Löb's axiom whose only open leaf is
`lobLeaf p`. -/
-- HOL: no direct counterpart; open derivation that ends in `lobLeaf`.
theorem lobLeaf_reached (p : String) :
    Cover (back (KH {transHorn})) {lobLeaf p} (goal (LOB_SCHEMA (.atom p))) := by
  have hC := isCalculus_K4.toHasRules
  -- The rules are, in this order: implication on the right, box on the right, box on
  -- the left. Then implication on the left has two premises, and the second is closed.
  refine .single (hC.reduce (.base (.impRight 0 0 0 0 _ _) (by simp))) <|
    .single (hC.reduce (.guard _ _ _ 0 1 _ (by simp [Sequent.labels]))) <|
    .single (hC.reduce (.base (.boxLeft 0 0 _ 0 1 _) (by simp))) <|
    .step (hC.reduce (.base (.impLeft _ _ _ 1 _ _) (by simp))) ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨.hole rfl, .step (hC.reduce (.base (.identity _ _ 0 1 (.atom p)) (by simp))) (by simp)⟩

/-- The recorded edges are not enough: `1` has no successor, so `□p` holds there. -/
-- HOL: no direct counterpart; the recorded edges do not refute `lobLeaf`.
example (p : String) : ¬SelfRefuting (lobLeaf p) := fun h =>
  h.right ⟨1, .box (.atom p)⟩ (by simp [lobLeaf]) fun v _ hv => by
    simp [candidateFrame, Signed.frame, ofSequent, lobLeaf] at hv

/-- The candidate for K4 has a loop at `1`, which has received all that it sends. -/
-- HOL: no direct counterpart; candidate of `lobLeaf` for K4.
theorem lobLeaf_candidate (p : String) :
    modeK4.candidate (lobLeaf p) = ⟨{x | x < 2}, fun x y => x < 2 ∧ y = 1⟩ := by
  have hflow : ∀ {x y}, (supported (lobLeaf p)).Flow modeK4 x y ↔ x = 0 ∧ y = 1 := by
    refine ⟨fun h => ?_, ?_⟩
    · induction h with
      | edge he => simpa [supported, lobLeaf] using he
      | refl h => simp [modeK4] at h
      | trans _ _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩
    · rintro ⟨rfl, rfl⟩
      exact .edge (by simp [supported, lobLeaf])
  have hbox : ∀ w b, (supported (lobLeaf p)).pos (.box b) w ↔
      w = 0 ∧ b = .imp (.box (.atom p)) (.atom p) := fun w b =>
    (supported_box (L := lobLeaf p)).trans (by simp [lobLeaf])
  refine candidate_eq (by simp [Sequent.fresh, Sequent.labels, lobLeaf]) (by simp +contextual) ?_
  simp only [Signed.Informed, Signed.sent, Signed.received, hflow, hbox]
  simp only [modeK4, Mode.Trans, Mode.Strict, Set.subset_def]
  intro x hx y hy
  interval_cases x <;> interval_cases y <;> simp

/-- With this loop the leaf is refuted. -/
-- HOL: labelled analogue of the countermodel for Löb's schema in `k4_decid.ml`.
example (p : String) : modeK4.SelfRefuting (lobLeaf p) := by
  unfold Mode.SelfRefuting
  rw [lobLeaf_candidate]
  constructor <;> simp +contextual [lobLeaf, anchor, Sequent.fresh, Sequent.labels, RelAtom.Holds,
    LFormula.Holds, Form.holds, candidateVal, Signed.val, ofSequent]

/-- The leaf `0R0, 0R1, 1R1, 0:□¬□p ⇒ 1:□p, 1:p`. -/
-- HOL: no direct counterpart; open leaf of a derivation of `¬□¬□p` in S4.
def clusterOrChain (p : String) : Sequent :=
  ⟨{⟨1, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩}, {⟨0, .box (.neg (.box (.atom p)))⟩},
    {⟨1, .box (.atom p)⟩, ⟨1, .atom p⟩}⟩

/-- In S4 there is an open derivation of `¬□¬□p` whose only open leaf is
`clusterOrChain p`. -/
-- HOL: no direct counterpart; open derivation that ends in `clusterOrChain`.
theorem clusterOrChain_reached (p : String) :
    Cover (back (KH {reflHorn, transHorn})) {clusterOrChain p}
      (goal (.neg (.box (.neg (.box (.atom p)))))) := by
  have hC := isCalculus_S4.toHasRules
  -- At `0`: negation on the right, reflexivity, box on the left, negation on the left.
  -- At `1`: box on the right, box on the left, negation on the left, reflexivity.
  exact .single (hC.reduce (.base (.negRight 0 0 0 0 _) (by simp))) <|
    .single (hC.record (e := ⟨0, 0⟩) (.inl ⟨rfl, rfl, by simp [Sequent.labels]⟩)) <|
    .single (hC.reduce (.base (.boxLeft 0 0 _ 0 0 _) (by simp))) <|
    .single (hC.reduce (.base (.negLeft _ _ _ 0 _) (by simp))) <|
    .single (hC.reduce (.guard _ _ _ 0 1 _ (by simp [Sequent.labels]))) <|
    .single (hC.reduce (.base (.boxLeft _ 0 _ 0 1 _) (by simp))) <|
    .single (hC.reduce (.base (.negLeft _ _ _ 1 _) (by simp))) <|
    .single (hC.record (e := ⟨1, 1⟩) (.inl ⟨rfl, rfl, by simp [Sequent.labels]⟩)) <|
    .hole rfl

/-- The recorded edges of this leaf lead from `0` to `1`, and from each label to
itself. -/
-- HOL: no direct counterpart; recorded edges of `clusterOrChain`.
theorem clusterOrChain_flow (p : String) {m : Mode} (hr : m.refl) {x y : Label} :
    (supported (clusterOrChain p)).Flow m x y ↔ x = y ∨ x = 0 ∧ y = 1 := by
  refine ⟨fun h => ?_, ?_⟩
  · induction h with
    | @edge x y he =>
        have he : (x = 1 ∧ y = 1) ∨ (x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = 0) := by
          simpa [supported, clusterOrChain] using he
        rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    | refl => exact .inl rfl
    | trans _ _ _ ih1 ih2 =>
        rcases ih1 with rfl | ⟨rfl, rfl⟩
        · exact ih2
        · exact .inr ⟨rfl, ih2.elim Eq.symm (·.2)⟩
  · rintro (rfl | ⟨rfl, rfl⟩)
    · exact .refl hr _
    · exact .edge (by simp [supported, clusterOrChain])

/-- The only true box of this leaf is at `0`. -/
-- HOL: no direct counterpart; true boxes of `clusterOrChain`.
theorem clusterOrChain_box (p : String) {w : Label} {b : Form} :
    (supported (clusterOrChain p)).pos (.box b) w ↔ w = 0 ∧ b = .neg (.box (.atom p)) :=
  (supported_box (L := clusterOrChain p)).trans (by simp [clusterOrChain])

/-- In S4 the candidate is a cluster: `0` and `1` send the same formula, and both
have received it. The edge from `1` to `0` is new. -/
-- HOL: no direct counterpart; candidate of `clusterOrChain` for S4.
theorem clusterOrChain_S4 (p : String) :
    modeS4.candidate (clusterOrChain p) = ⟨{x | x < 2}, fun x y => x < 2 ∧ y < 2⟩ := by
  refine candidate_eq (by simp [Sequent.fresh, Sequent.labels, clusterOrChain]) (by simp) ?_
  simp only [Signed.Informed, Signed.sent, Signed.received,
    clusterOrChain_flow p (m := modeS4) rfl, clusterOrChain_box]
  simp only [modeS4, Mode.Trans, Mode.Strict, Set.subset_def]
  intro x hx y hy
  interval_cases x <;> interval_cases y <;> simp

/-- In Grz the candidate is a chain: since `0` and `1` send the same formula, only
the recorded edges count. -/
-- HOL: no direct counterpart; candidate of `clusterOrChain` for Grz.
theorem clusterOrChain_Grz (p : String) :
    modeGrz.candidate (clusterOrChain p) = ⟨{x | x < 2}, fun x y => x ≤ y ∧ y < 2⟩ := by
  refine candidate_eq (by simp [Sequent.fresh, Sequent.labels, clusterOrChain])
    (fun x y h => ⟨h.1.trans_lt h.2, h.2⟩) ?_
  simp only [Signed.Informed, Signed.sent, Signed.received,
    clusterOrChain_flow p (m := modeGrz) rfl, clusterOrChain_box]
  simp only [modeGrz, Mode.Trans, Mode.Strict, Set.subset_def]
  intro x hx y hy
  interval_cases x <;> interval_cases y <;> simp

/-- Both candidates refute the leaf. -/
-- HOL: no direct counterpart; two countermodels of `¬□¬□p`.
example (p : String) :
    modeS4.SelfRefuting (clusterOrChain p) ∧ modeGrz.SelfRefuting (clusterOrChain p) := by
  unfold Mode.SelfRefuting
  rw [clusterOrChain_S4, clusterOrChain_Grz]
  refine ⟨?_, ?_⟩ <;> constructor <;>
    simp +contextual [clusterOrChain, anchor, Sequent.fresh, Sequent.labels, RelAtom.Holds,
      LFormula.Holds, Form.holds, candidateVal, Signed.val, ofSequent]
  -- In both cases `1` is a successor of every world, and `p` is false there.
  exacts [fun _ _ => ⟨1, le_rfl⟩, ⟨1, le_rfl⟩, fun _ h => ⟨1, le_rfl, h⟩, ⟨1, le_rfl, by simp⟩]

/-! ## GL and Grz -/

/-- Löb's axiom is derivable in GL. -/
-- HOL: labelled analogue of the test of Löb's schema in `gl_decid.ml`.
theorem lob_GL (p : Form) : Derivable calcGL (goal (LOB_SCHEMA p)) := by
  rw [GL_formula]
  rintro F ⟨htr, hwf⟩ V w hw hante
  simp only [Form.holds] at hante ⊢
  intro y hy hwy
  induction y using hwf.induction with
  | h y ih => exact hante y hy hwy fun z hz hyz => ih z hyz hz (htr w y z hw hy hz hwy hyz)

/-- Hence no leaf of K4 refutes it with the recorded edges alone, however many labels it
has. The leaf `lobLeaf` refutes it with the loop added by its candidate. -/
-- HOL: no direct counterpart; compare the example for Löb's schema in `k4_decid.ml`, where
-- the loop check adds an edge.
example (p : Form) {L : Sequent} (hL : modeK4.Ordered L) :
    (LOB_SCHEMA p).holdsIn (modeK4.recorded L) := K4_recorded (lob_GL p) hL

/-- `□p → p` is not derivable in GL: take a single irreflexive world. -/
-- HOL: labelled analogue of the countermodel for `Box a --> a` in `gl_decid.ml`.
example : ¬Derivable calcGL (goal (.imp (.box (.atom "p")) (.atom "p"))) := by
  rw [GL_formula]
  intro h
  have := h ⟨{0}, fun _ _ => False⟩ ⟨fun _ _ _ _ _ _ h _ => h, ⟨fun x => ⟨x, fun _ h => h.elim⟩⟩⟩
    (fun _ _ => False) 0 rfl
  simp [Form.holds] at this

/-- The axiom of Grz is derivable in Grz. -/
-- HOL: labelled analogue of the test of the axiom of Grz in `grz_tests.ml`.
theorem grz_Grz (p : Form) : Derivable calcGrz (goal (GRZ_SCHEMA p)) :=
  (Grz_finite _).mpr fun F ⟨hF, hr, ha, ht⟩ =>
    (MODAL_RTWN F.worlds F.rel ((IN_FINITE_FRAME F).mp hF).2.1).mp
      (GrzFrame.of_finite hF hr ha ht) p

/-- Hence no leaf of S4 refutes it with the recorded edges alone. -/
-- HOL: no direct counterpart; compare the example for the axiom of Grz in `s4_decid.ml`,
-- where the loop check adds an edge.
example (p : Form) {L : Sequent} (hL : modeS4.Ordered L) :
    (GRZ_SCHEMA p).holdsIn (modeS4.recorded L) := S4_recorded (grz_Grz p) hL

/-- The axiom of Grz is not derivable in S4: take a cluster of two worlds. -/
-- HOL: labelled analogue of the countermodel for the axiom of Grz in `s4_decid.ml`.
example : ¬Derivable (KH {reflHorn, transHorn}) (goal (GRZ_SCHEMA (.atom "p"))) := by
  rw [S4_finite]
  intro h
  have := h ⟨{0, 1}, fun x y => x ∈ ({0, 1} : Set ℕ) ∧ y ∈ ({0, 1} : Set ℕ)⟩
    ⟨(IN_FINITE_FRAME _).mpr ⟨⟨0, by simp⟩, fun _ _ h => h, by simp⟩, fun _ h => ⟨h, h⟩,
      fun _ _ _ _ _ _ h1 h2 => ⟨h1.1, h2.2⟩⟩ (fun _ x => x = 1) 0 (by simp)
  simp [GRZ_SCHEMA, Form.holds] at this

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

/-- For GL, completeness needs some restriction on the edges of the sequent. The
sequent `0R0 ⇒` is valid, because no world of a GL frame sees itself, but it is not
derivable, because no rule takes advantage of the edge. -/
-- HOL: no direct counterpart; incompleteness of `calcGL` for sequents with loops.
example : (∀ F : Frame Label, GLFrame F → Sequent.ValidOn F ⟨{⟨0, 0⟩}, 0, 0⟩) ∧
    ¬Derivable calcGL ⟨{⟨0, 0⟩}, 0, 0⟩ := by
  constructor
  · intro F hF V ρ hρ hc
    exact hF.2.irrefl.irrefl _ (hc.relations ⟨0, 0⟩ (by simp))
  · -- A structure with all the edges and no marks respects the rules.
    let X : Signed Label := ⟨Set.univ, fun _ _ => True, fun _ _ => False, fun _ _ => False⟩
    have hX : X.Respects calcGL :=
      respects_KGH ⟨by constructor <;> simp [X], by simp [X], by simp [X]⟩
        (by simp [Signed.Witnesses, X]) (by simp [horn_trans, TRANSITIVE, X])
    exact hX.not_derivable (ρ := id) ⟨by simp [X], by simp [X], by simp, by simp⟩

end HOLMS.OpenDerivations
