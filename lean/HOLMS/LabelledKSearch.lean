import HOLMS.LabelledK

/-!
# Fair backward search for labelled K

This experimental module isolates the proof-theoretic core needed by a direct
completeness proof for the labelled calculus `K`.  It does not use Hilbert
completeness: backward search follows the primitive labelled rules exactly, so
no weakening, renaming, or cut theorem is needed to preserve
non-derivability.
-/

namespace HOLMS.Labelled

/-! ## Reassembling derivations from local steps -/

private theorem exists_valid_children {C : Calculus}
    (premises : List Sequent)
    (hderivable : ∀ premise ∈ premises, Derivable C premise) :
    ∃ children : List ProofTree,
      children.map ProofTree.conclusion = premises ∧
        ∀ child ∈ children, Valid C child := by
  induction premises with
  | nil =>
      exact ⟨[], rfl, by simp⟩
  | cons premise premises ih =>
      obtain ⟨tree, htree, hconclusion⟩ :=
        hderivable premise (by simp)
      obtain ⟨children, hchildren, hvalid⟩ :=
        ih (by
          intro other hother
          exact hderivable other (by simp [hother]))
      refine ⟨tree :: children, ?_, ?_⟩
      · simp only [List.map_cons, hconclusion, hchildren]
      · intro child hchild
        simp only [List.mem_cons] at hchild
        rcases hchild with rfl | hchild
        · exact htree
        · exact hvalid child hchild

/-- If every premise of an admitted local step is derivable, then so is its
conclusion.  This is the list-arity counterpart of `Valid.unary` and
`Valid.binary`. -/
theorem Derivable.ofStep {C : Calculus} {rule : Rule}
    {premises : List Sequent} {conclusion : Sequent}
    (hstep : C.step rule premises conclusion)
    (hderivable : ∀ premise ∈ premises, Derivable C premise) :
    Derivable C conclusion := by
  obtain ⟨children, hconclusions, hchildren⟩ :=
    exists_valid_children premises hderivable
  refine ⟨.node conclusion rule children, ?_, rfl⟩
  apply Valid.node
  · simpa only [hconclusions] using hstep
  · exact hchildren

/-- Unary specialization of `Derivable.ofStep`. -/
theorem Derivable.ofUnaryStep {C : Calculus} {rule : Rule}
    {premise conclusion : Sequent}
    (hstep : C.step rule [premise] conclusion)
    (hderivable : Derivable C premise) : Derivable C conclusion := by
  apply Derivable.ofStep hstep
  simpa using hderivable

/-- Binary specialization of `Derivable.ofStep`. -/
theorem Derivable.ofBinaryStep {C : Calculus} {rule : Rule}
    {leftPremise rightPremise conclusion : Sequent}
    (hstep : C.step rule [leftPremise, rightPremise] conclusion)
    (hleft : Derivable C leftPremise)
    (hright : Derivable C rightPremise) : Derivable C conclusion := by
  apply Derivable.ofStep hstep
  intro premise hpremise
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpremise
  rcases hpremise with rfl | rfl
  · exact hleft
  · exact hright

/-! ## Fair-search tasks and exact backward reductions -/

/-- A search obligation identifies one primitive K-rule instance up to its
side contexts.  The target of `boxRight` is deliberately omitted: it is chosen
fresh when the task is reduced. -/
inductive KTask where
  | identity (x : Label) (a : Form)
  | falsumLeft (x : Label)
  | verumRight (x : Label)
  | verumLeft (x : Label)
  | falsumRight (x : Label)
  | negLeft (x : Label) (a : Form)
  | negRight (x : Label) (a : Form)
  | conjLeft (x : Label) (a b : Form)
  | conjRight (x : Label) (a b : Form)
  | disjLeft (x : Label) (a b : Form)
  | disjRight (x : Label) (a b : Form)
  | impLeft (x : Label) (a b : Form)
  | impRight (x : Label) (a b : Form)
  | iffLeft (x : Label) (a b : Form)
  | iffRight (x : Label) (a b : Form)
  | boxLeft (x y : Label) (a : Form)
  | boxRight (x : Label) (a : Form)
  deriving DecidableEq, Repr, Countable

/-- `KReduction task conclusion premises` records the exact backward
expansion selected by a task.  Its constructors mirror the primitive rule
relations, but `boxRight` chooses its fresh target as part of the reduction. -/
inductive KReduction : KTask → Sequent → List Sequent → Prop where
  | identity (r g d) (x a) :
      KReduction (.identity x a)
        ⟨r, ⟨x, a⟩ ::ₘ g, ⟨x, a⟩ ::ₘ d⟩ []
  | falsumLeft (r g d) (x) :
      KReduction (.falsumLeft x)
        ⟨r, ⟨x, .falsum⟩ ::ₘ g, d⟩ []
  | verumRight (r g d) (x) :
      KReduction (.verumRight x)
        ⟨r, g, ⟨x, .verum⟩ ::ₘ d⟩ []
  | verumLeft (r g d) (x) :
      KReduction (.verumLeft x)
        ⟨r, ⟨x, .verum⟩ ::ₘ g, d⟩
        [⟨r, g, d⟩]
  | falsumRight (r g d) (x) :
      KReduction (.falsumRight x)
        ⟨r, g, ⟨x, .falsum⟩ ::ₘ d⟩
        [⟨r, g, d⟩]
  | negLeft (r g d) (x a) :
      KReduction (.negLeft x a)
        ⟨r, ⟨x, .neg a⟩ ::ₘ g, d⟩
        [⟨r, g, ⟨x, a⟩ ::ₘ d⟩]
  | negRight (r g d) (x a) :
      KReduction (.negRight x a)
        ⟨r, g, ⟨x, .neg a⟩ ::ₘ d⟩
        [⟨r, ⟨x, a⟩ ::ₘ g, d⟩]
  | conjLeft (r g d) (x a b) :
      KReduction (.conjLeft x a b)
        ⟨r, ⟨x, .conj a b⟩ ::ₘ g, d⟩
        [⟨r, ⟨x, a⟩ ::ₘ ⟨x, b⟩ ::ₘ g, d⟩]
  | conjRight (r g d) (x a b) :
      KReduction (.conjRight x a b)
        ⟨r, g, ⟨x, .conj a b⟩ ::ₘ d⟩
        [⟨r, g, ⟨x, a⟩ ::ₘ d⟩,
         ⟨r, g, ⟨x, b⟩ ::ₘ d⟩]
  | disjLeft (r g d) (x a b) :
      KReduction (.disjLeft x a b)
        ⟨r, ⟨x, .disj a b⟩ ::ₘ g, d⟩
        [⟨r, ⟨x, a⟩ ::ₘ g, d⟩,
         ⟨r, ⟨x, b⟩ ::ₘ g, d⟩]
  | disjRight (r g d) (x a b) :
      KReduction (.disjRight x a b)
        ⟨r, g, ⟨x, .disj a b⟩ ::ₘ d⟩
        [⟨r, g, ⟨x, a⟩ ::ₘ ⟨x, b⟩ ::ₘ d⟩]
  | impLeft (r g d) (x a b) :
      KReduction (.impLeft x a b)
        ⟨r, ⟨x, .imp a b⟩ ::ₘ g, d⟩
        [⟨r, g, ⟨x, a⟩ ::ₘ d⟩,
         ⟨r, ⟨x, b⟩ ::ₘ g, d⟩]
  | impRight (r g d) (x a b) :
      KReduction (.impRight x a b)
        ⟨r, g, ⟨x, .imp a b⟩ ::ₘ d⟩
        [⟨r, ⟨x, a⟩ ::ₘ g, ⟨x, b⟩ ::ₘ d⟩]
  | iffLeft (r g d) (x a b) :
      KReduction (.iffLeft x a b)
        ⟨r, ⟨x, .iff a b⟩ ::ₘ g, d⟩
        [⟨r, ⟨x, .imp a b⟩ ::ₘ ⟨x, .imp b a⟩ ::ₘ g, d⟩]
  | iffRight (r g d) (x a b) :
      KReduction (.iffRight x a b)
        ⟨r, g, ⟨x, .iff a b⟩ ::ₘ d⟩
        [⟨r, ⟨x, a⟩ ::ₘ g, ⟨x, b⟩ ::ₘ d⟩,
         ⟨r, ⟨x, b⟩ ::ₘ g, ⟨x, a⟩ ::ₘ d⟩]
  | boxLeft (r g d) (x y a) :
      KReduction (.boxLeft x y a)
        ⟨⟨x, y⟩ ::ₘ r, ⟨x, .box a⟩ ::ₘ g, d⟩
        [⟨⟨x, y⟩ ::ₘ r,
          ⟨y, a⟩ ::ₘ ⟨x, .box a⟩ ::ₘ g, d⟩]
  | boxRight (r g d) (x y a)
      (fresh : y ∉ (Sequent.mk r g (⟨x, .box a⟩ ::ₘ d)).labels) :
      KReduction (.boxRight x a)
        ⟨r, g, ⟨x, .box a⟩ ::ₘ d⟩
        [⟨⟨x, y⟩ ::ₘ r, g, ⟨y, a⟩ ::ₘ d⟩]

/-- Every search reduction is an actual local step of labelled K. -/
theorem KReduction.toStep {task : KTask} {conclusion : Sequent}
    {premises : List Sequent} (h : KReduction task conclusion premises) :
    ∃ rule : Rule, K.step rule premises conclusion := by
  cases h with
  | identity r g d x a =>
      refine ⟨⟨"identity", [.label x, .formula a]⟩, ?_⟩
      apply HasPropositionalCore.admitted
      simpa [Calculus.step, propositionalCalculus, Calculus.unions,
        Calculus.union, Calculus.singleton, Calculus.empty] using
        IdentityStep.identity r g d x a
  | falsumLeft r g d x =>
      refine ⟨⟨"falsumLeft", [.label x]⟩, ?_⟩
      apply HasPropositionalCore.admitted
      simpa [Calculus.step, propositionalCalculus, Calculus.unions,
        Calculus.union, Calculus.singleton, Calculus.empty] using
        FalsumLeftStep.falsumLeft r g d x
  | verumRight r g d x =>
      refine ⟨⟨"verumRight", [.label x]⟩, ?_⟩
      apply HasPropositionalCore.admitted
      simpa [Calculus.step, propositionalCalculus, Calculus.unions,
        Calculus.union, Calculus.singleton, Calculus.empty] using
        VerumRightStep.verumRight r g d x
  | verumLeft r g d x =>
      refine ⟨⟨"verumLeft", [.label x]⟩, ?_⟩
      apply HasPropositionalCore.admitted
      simpa [Calculus.step, propositionalCalculus, Calculus.unions,
        Calculus.union, Calculus.singleton, Calculus.empty] using
        VerumLeftStep.verumLeft r g d x
  | falsumRight r g d x =>
      refine ⟨⟨"falsumRight", [.label x]⟩, ?_⟩
      apply HasPropositionalCore.admitted
      simpa [Calculus.step, propositionalCalculus, Calculus.unions,
        Calculus.union, Calculus.singleton, Calculus.empty] using
        FalsumRightStep.falsumRight r g d x
  | negLeft r g d x a =>
      refine ⟨⟨"negLeft", [.label x, .formula a]⟩, ?_⟩
      apply HasPropositionalCore.admitted
      simpa [Calculus.step, propositionalCalculus, Calculus.unions,
        Calculus.union, Calculus.singleton, Calculus.empty] using
        NegLeftStep.negLeft r g d x a
  | negRight r g d x a =>
      refine ⟨⟨"negRight", [.label x, .formula a]⟩, ?_⟩
      apply HasPropositionalCore.admitted
      simpa [Calculus.step, propositionalCalculus, Calculus.unions,
        Calculus.union, Calculus.singleton, Calculus.empty] using
        NegRightStep.negRight r g d x a
  | conjLeft r g d x a b =>
      refine ⟨⟨"conjLeft", [.label x, .formula a, .formula b]⟩, ?_⟩
      apply HasPropositionalCore.admitted
      simpa [Calculus.step, propositionalCalculus, Calculus.unions,
        Calculus.union, Calculus.singleton, Calculus.empty] using
        ConjLeftStep.conjLeft r g d x a b
  | conjRight r g d x a b =>
      refine ⟨⟨"conjRight", [.label x, .formula a, .formula b]⟩, ?_⟩
      apply HasPropositionalCore.admitted
      simpa [Calculus.step, propositionalCalculus, Calculus.unions,
        Calculus.union, Calculus.singleton, Calculus.empty] using
        ConjRightStep.conjRight r g d x a b
  | disjLeft r g d x a b =>
      refine ⟨⟨"disjLeft", [.label x, .formula a, .formula b]⟩, ?_⟩
      apply HasPropositionalCore.admitted
      simpa [Calculus.step, propositionalCalculus, Calculus.unions,
        Calculus.union, Calculus.singleton, Calculus.empty] using
        DisjLeftStep.disjLeft r g d x a b
  | disjRight r g d x a b =>
      refine ⟨⟨"disjRight", [.label x, .formula a, .formula b]⟩, ?_⟩
      apply HasPropositionalCore.admitted
      simpa [Calculus.step, propositionalCalculus, Calculus.unions,
        Calculus.union, Calculus.singleton, Calculus.empty] using
        DisjRightStep.disjRight r g d x a b
  | impLeft r g d x a b =>
      refine ⟨⟨"impLeft", [.label x, .formula a, .formula b]⟩, ?_⟩
      apply HasPropositionalCore.admitted
      simpa [Calculus.step, propositionalCalculus, Calculus.unions,
        Calculus.union, Calculus.singleton, Calculus.empty] using
        ImpLeftStep.impLeft r g d x a b
  | impRight r g d x a b =>
      refine ⟨⟨"impRight", [.label x, .formula a, .formula b]⟩, ?_⟩
      apply HasPropositionalCore.admitted
      simpa [Calculus.step, propositionalCalculus, Calculus.unions,
        Calculus.union, Calculus.singleton, Calculus.empty] using
        ImpRightStep.impRight r g d x a b
  | iffLeft r g d x a b =>
      refine ⟨⟨"iffLeft", [.label x, .formula a, .formula b]⟩, ?_⟩
      apply HasPropositionalCore.admitted
      simpa [Calculus.step, propositionalCalculus, Calculus.unions,
        Calculus.union, Calculus.singleton, Calculus.empty] using
        IffLeftStep.iffLeft r g d x a b
  | iffRight r g d x a b =>
      refine ⟨⟨"iffRight", [.label x, .formula a, .formula b]⟩, ?_⟩
      apply HasPropositionalCore.admitted
      simpa [Calculus.step, propositionalCalculus, Calculus.unions,
        Calculus.union, Calculus.singleton, Calculus.empty] using
        IffRightStep.iffRight r g d x a b
  | boxLeft r g d x y a =>
      refine ⟨⟨"boxLeft", [.label x, .label y, .formula a]⟩, ?_⟩
      apply HasBoxLeft.admitted
      simpa [Calculus.step, Calculus.singleton] using
        BoxLeftStep.boxLeft r g d x y a
  | boxRight r g d x y a fresh =>
      refine ⟨⟨"boxRight", [.label x, .label y, .formula a]⟩, ?_⟩
      apply HasBoxRight.admitted
      simpa [Calculus.step, Calculus.singleton] using
        BoxRightStep.boxRight r g d x y a fresh

/-- A backward reduction of an underivable conclusion has an underivable
premise.  Zero-premise reductions therefore cannot occur on an open branch. -/
theorem KReduction.exists_not_derivable_premise
    {task : KTask} {conclusion : Sequent} {premises : List Sequent}
    (hreduction : KReduction task conclusion premises)
    (hopen : ¬Derivable K conclusion) :
    ∃ premise ∈ premises, ¬Derivable K premise := by
  classical
  obtain ⟨rule, hstep⟩ := hreduction.toStep
  by_contra hnone
  apply hopen
  apply Derivable.ofStep hstep
  intro premise hpremise
  by_contra hnot
  exact hnone ⟨premise, hpremise, hnot⟩

/-- In particular, an open conclusion has no terminal reduction. -/
theorem KReduction.premises_nonempty
    {task : KTask} {conclusion : Sequent} {premises : List Sequent}
    (hreduction : KReduction task conclusion premises)
    (hopen : ¬Derivable K conclusion) : premises ≠ [] := by
  obtain ⟨premise, hpremise, _⟩ :=
    hreduction.exists_not_derivable_premise hopen
  intro hempty
  subst premises
  simp at hpremise

end HOLMS.Labelled
