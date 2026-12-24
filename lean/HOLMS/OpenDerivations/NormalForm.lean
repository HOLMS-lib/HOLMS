import HOLMS.OpenDerivations.Guided

/-!
# Termination of the guided search and normal form for K

The search of `Guided`, which always repairs a smallest error of the candidate
countermodel, terminates from every labelled sequent, however the smallest
errors are chosen (`repair_wellFounded`). It uses no loop check, no fairness
condition, and no agenda.

It follows that every sequent has a *finite* open derivation in K all of whose
open leaves are refuted by their own candidates (`normal_form`). In terms of raw
proof trees (`normal_form_tree`), each open leaf gives a countermodel of the
root, and the sequent is derivable iff no leaf is open.

The proof of termination rests on two facts.

* A numeric measure, `work`, decreases at each step. The cost of a box pays in
  advance for the world it may create and for everything that true boxes may
  transmit there.
* No box-left step is repeated. The formula `b` that a step transmits to `y` may
  later be decomposed, hence disappear from the sequent; the invariant
  `Invariant.hist` states that the smaller formulas now present still guarantee
  the truth of `b` at `y`. If `x:□b` is a *smallest* error, these smaller
  formulas are correct in the candidate, so `b` holds at `y`, and `y` is not
  where `□b` fails.

The search is given as a relation between sequents, not as an executable
function. `LoopCheck` treats K together with other logics, by a different search
that gives a bound on the size of the countermodels; `FiniteFrames` states
completeness for finite frames.

This module is a Lean-specific development with no direct counterpart in HOL
Light.
-/

namespace HOLMS.OpenDerivations
open HOLMS.Labelled

/-! ## Costs -/

/-- One layer of `cost`, given the cost of the boxes. -/
-- HOL: no direct counterpart; recursion on formulas inside `cost`.
def costStep (boxCost : Form → ℕ) : Form → ℕ
  | .falsum | .verum | .atom _ => 1
  | .neg a => 1 + costStep boxCost a
  | .conj a b | .disj a b | .imp a b => 1 + costStep boxCost a + costStep boxCost b
  | .iff a b => 3 + 2 * costStep boxCost a + 2 * costStep boxCost b
  | .box a => boxCost a

/-- The cost of an occurrence at a label of level `n`. A box pays in advance for
the world it may create and for all the formulas of `Φ` that true boxes may
transmit there. -/
-- HOL: no direct counterpart; weight of a formula in the termination measure.
def cost (Φ : Finset Form) : ℕ → Form → ℕ
  | 0 => costStep fun _ => 0
  | n + 1 => costStep fun a => 1 + cost Φ n a + ∑ b ∈ Φ, (1 + cost Φ n b)

section CostEquations
-- Unfolding equations for `cost`. The propositional ones do not depend on the level.
variable (Φ : Finset Form) (n : ℕ) (a b : Form)
-- HOL: no direct counterpart; unfolding of `cost` at falsity.
private theorem cost_falsum : cost Φ n .falsum = 1 := by cases n <;> rfl
-- HOL: no direct counterpart; unfolding of `cost` at truth.
private theorem cost_verum : cost Φ n .verum = 1 := by cases n <;> rfl
-- HOL: no direct counterpart; unfolding of `cost` at negation.
private theorem cost_neg : cost Φ n (.neg a) = 1 + cost Φ n a := by cases n <;> rfl
-- HOL: no direct counterpart; unfolding of `cost` at conjunction.
private theorem cost_conj : cost Φ n (.conj a b) = 1 + cost Φ n a + cost Φ n b := by cases n <;> rfl
-- HOL: no direct counterpart; unfolding of `cost` at disjunction.
private theorem cost_disj : cost Φ n (.disj a b) = 1 + cost Φ n a + cost Φ n b := by cases n <;> rfl
-- HOL: no direct counterpart; unfolding of `cost` at implication.
private theorem cost_imp : cost Φ n (.imp a b) = 1 + cost Φ n a + cost Φ n b := by cases n <;> rfl
-- HOL: no direct counterpart; unfolding of `cost` at the biconditional.
private theorem cost_iff : cost Φ n (.iff a b) = 3 + 2 * cost Φ n a + 2 * cost Φ n b := by
  cases n <;> rfl
-- HOL: no direct counterpart; unfolding of `cost` at box.
private theorem cost_box :
    cost Φ (n + 1) (.box a) = 1 + cost Φ n a + ∑ b ∈ Φ, (1 + cost Φ n b) := rfl
end CostEquations

/-- Propositional rules decrease the total cost. -/
-- HOL: no direct counterpart; behaviour of `cost` under the propositional rules.
theorem pieces_cheaper (φ : SignedForm) (h : Decomposable φ.2) (Φ : Finset Form) (n : ℕ) :
    ∀ l ∈ pieces φ, (l.map fun ψ => cost Φ n ψ.2).sum < cost Φ n φ.2 := by
  obtain ⟨_ | _, A⟩ := φ <;> cases A <;> first | exact h.elim | skip
  all_goals
    simp only [pieces, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, false_implies, implies_true,
      cost_falsum, cost_verum, cost_neg, cost_conj, cost_disj, cost_imp, cost_iff]
  all_goals omega

/-!
## The state of the search

Besides the sequent `s`, the state consists of a history `D` of the box-left
steps already made and of a level `ℓ x` for each label, which bounds the modal
depth of the formulas at `x`.
-/

/-- The box-left steps already made: pairs of an edge and a transmitted formula. -/
-- HOL: no direct counterpart; record of the box-left steps already made.
abbrev History := Finset (RelAtom × Form)

/-- Cost of the transmissions along the edges `R` that have not been made yet. -/
-- HOL: no direct counterpart; part of the measure that pays for box-left steps.
def transmissionWork (Φ : Finset Form) (R : Finset RelAtom) (D : History) (ℓ : Label → ℕ) : ℕ :=
  ∑ t ∈ (R ×ˢ Φ) \ D, (1 + cost Φ (ℓ t.1.target) t.2)

/-- Cost of the formulas on one side of a sequent. -/
-- HOL: no direct counterpart; part of the measure that pays for the formulas present.
def formulaWork (Φ : Finset Form) (m : Multiset LFormula) (ℓ : Label → ℕ) : ℕ :=
  (m.map fun φ => cost Φ (ℓ φ.label) φ.formula).sum

/-- The termination measure: the formulas still to be decomposed, and the
transmissions of true boxes still to be made. -/
-- HOL: no direct counterpart; termination measure of the guided search.
def work (Φ : Finset Form) (s : Sequent) (D : History) (ℓ : Label → ℕ) : ℕ :=
  formulaWork Φ s.left ℓ + formulaWork Φ s.right ℓ + transmissionWork Φ s.relations.toFinset D ℓ

/-- Effect on the measure of adding a formula. -/
-- HOL: no direct counterpart; effect of `put` on the measure.
theorem work_put (Φ x φ s D ℓ) :
    work Φ (put x φ s) D ℓ = work Φ s D ℓ + cost Φ (ℓ x) φ.2 := by
  obtain ⟨_ | _, A⟩ := φ <;> simp [work, put, formulaWork] <;> omega

/-- Effect on the measure of adding several formulas. -/
-- HOL: no direct counterpart; effect of `putAll` on the measure.
theorem work_putAll (Φ x l s D ℓ) :
    work Φ (putAll x l s) D ℓ = work Φ s D ℓ + (l.map fun ψ => cost Φ (ℓ x) ψ.2).sum := by
  induction l with
  | nil => simp [putAll]
  | cons φ l ih =>
      have : putAll x (φ :: l) s = put x φ (putAll x l s) := rfl
      rw [this, work_put, ih, List.map_cons, List.sum_cons]; omega

/-- The invariant of the search. -/
-- HOL: no direct counterpart; invariant of the guided search.
structure Invariant (Φ : Finset Form) (s : Sequent) (D : History) (ℓ : Label → ℕ) : Prop where
  /-- Formulas stay in `Φ`, within the level of their label. -/
  -- HOL: no direct counterpart; clause on formulas and levels.
  form : ∀ x φ, Marked s x φ → φ.2 ∈ Φ ∧ modalDepth φ.2 ≤ ℓ x
  /-- Levels decrease by at most one along an edge. -/
  -- HOL: no direct counterpart; clause on edges and levels.
  edge : ∀ e ∈ s.relations, ℓ e.source ≤ ℓ e.target + 1
  /-- A transmitted formula may have been decomposed since, but its truth is
  still guaranteed by the formulas of at most its size that are now present. -/
  -- HOL: no direct counterpart; clause on the recorded box-left steps.
  hist : ∀ e b, (e, b) ∈ D → ∀ (F : Frame Label) (V : Valuation Label), F.worlds = Set.univ →
    (∀ e ∈ s.relations, F.rel e.source e.target) →
    (∀ z ψ, Marked s z ψ → size ψ.2 ≤ size b → Agrees F V z ψ) → Form.holds F V b e.target

/-- The measure depends only on the levels of the labels that occur. -/
-- HOL: no direct counterpart; independence of the measure from the labels not in use.
theorem work_congr {Φ s D ℓ ℓ'} (h : ∀ l ∈ s.labels, ℓ' l = ℓ l) :
    work Φ s D ℓ' = work Φ s D ℓ := by
  have h1 : ∀ φ ∈ s.left, ℓ' φ.label = ℓ φ.label := fun φ hφ =>
    h _ (marked_labels (φ := (true, φ.formula)) hφ)
  have h2 : ∀ φ ∈ s.right, ℓ' φ.label = ℓ φ.label := fun φ hφ =>
    h _ (marked_labels (φ := (false, φ.formula)) hφ)
  have h3 : ∀ e ∈ s.relations, ℓ' e.target = ℓ e.target := fun e he => h _ (edge_labels he).2
  unfold work formulaWork transmissionWork
  congr 1
  · congr 1
    · exact congrArg _ (Multiset.map_congr rfl fun φ hφ => by rw [h1 φ hφ])
    · exact congrArg _ (Multiset.map_congr rfl fun φ hφ => by rw [h2 φ hφ])
  · refine Finset.sum_congr rfl fun t ht => ?_
    have : t.1 ∈ s.relations := by
      have := (Finset.mem_product.mp (Finset.mem_sdiff.mp ht).1).1
      simpa using this
    rw [h3 _ this]

/-! ## The three steps that go on -/

/-- Decomposing a formula preserves the invariant and decreases the measure. -/
-- HOL: no direct counterpart; termination argument for a propositional step.
theorem Invariant.decompose {Φ x φ c D ℓ} (hΦ : RuleClosed Φ) (hred : Decomposable φ.2)
    (hI : Invariant Φ (put x φ c) D ℓ) {l} (hl : l ∈ pieces φ) :
    Invariant Φ (putAll x l c) D ℓ ∧ work Φ (putAll x l c) D ℓ < work Φ (put x φ c) D ℓ := by
  have hsz := pieces_smaller φ hred l hl
  have hφ := hI.form x φ (marked_put.mpr (.inl ⟨rfl, rfl⟩))
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro y ψ hy
    rcases marked_putAll.mp hy with ⟨rfl, hψ⟩ | hy
    · exact ⟨(hΦ φ hφ.1).1 l hl ψ hψ, (hsz ψ hψ).2.trans hφ.2⟩
    · exact hI.form y ψ (marked_put.mpr (.inr hy))
  · intro e he
    rw [putAll_relations] at he
    exact hI.edge e (by rwa [put_relations])
  · intro e b hb F V hw hrel hsmall
    refine hI.hist e b hb F V hw (by rwa [put_relations, ← putAll_relations x l c]) ?_
    intro z ψ hz hle
    rcases marked_put.mp hz with ⟨rfl, rfl⟩ | hz
    · exact (agrees_iff_pieces F V z ψ hred).mpr ⟨l, hl, fun χ hχ =>
        hsmall z χ (marked_putAll.mpr (.inl ⟨rfl, hχ⟩)) ((hsz χ hχ).1.le.trans hle)⟩
    · exact hsmall z ψ (marked_putAll.mpr (.inr hz)) hle
  · have hc := pieces_cheaper φ hred Φ (ℓ x) l hl
    rw [work_putAll, work_put]; omega

/-- Creating a witness for a false box preserves the invariant, for a suitable
level of the new label, and decreases the measure. -/
-- HOL: no direct counterpart; termination argument for a box-right step.
theorem Invariant.witness {Φ r g d x y a D ℓ} (hΦ : RuleClosed Φ)
    (fresh : y ∉ (Sequent.mk r g (⟨x, .box a⟩ ::ₘ d)).labels)
    (hI : Invariant Φ ⟨r, g, ⟨x, .box a⟩ ::ₘ d⟩ D ℓ) :
    ∃ ℓ', Invariant Φ ⟨⟨x, y⟩ ::ₘ r, g, ⟨y, a⟩ ::ₘ d⟩ D ℓ' ∧
      work Φ ⟨⟨x, y⟩ ::ₘ r, g, ⟨y, a⟩ ::ₘ d⟩ D ℓ' <
        work Φ ⟨r, g, ⟨x, .box a⟩ ::ₘ d⟩ D ℓ := by
  set s : Sequent := put x (false, .box a) ⟨r, g, d⟩ with hs
  change y ∉ s.labels at fresh
  change Invariant Φ s D ℓ at hI
  have hin : Marked s x (false, .box a) := marked_put.mpr (.inl ⟨rfl, rfl⟩)
  have hform := hI.form x _ hin
  have hmd : modalDepth a + 1 ≤ ℓ x := hform.2
  have hxy : x ≠ y := fun h => fresh (h ▸ marked_labels hin)
  -- The new label is one level below its predecessor.
  set ℓ' := Function.update ℓ y (ℓ x - 1) with hℓ'
  have hℓ : ∀ l ∈ s.labels, ℓ' l = ℓ l := fun l hl => by
    have : l ≠ y := fun h => fresh (h ▸ hl)
    simp [hℓ', this]
  have hy' : ℓ' y = ℓ x - 1 := by simp [hℓ']
  have hx' : ℓ' x = ℓ x := hℓ x (marked_labels hin)
  refine ⟨ℓ', ⟨?_, ?_, ?_⟩, ?_⟩
  · intro z ψ hz
    have hz' : (z = y ∧ ψ = (false, a)) ∨ Marked ⟨r, g, d⟩ z ψ :=
      marked_put (s := ⟨⟨x, y⟩ ::ₘ r, g, d⟩) (φ := (false, a)) |>.mp hz |>.imp id
        (by obtain ⟨_ | _, B⟩ := ψ <;> exact id)
    rcases hz' with ⟨rfl, rfl⟩ | hz'
    · exact ⟨(hΦ _ hform.1).2 a rfl, by rw [hy']; show modalDepth a ≤ _; omega⟩
    · have hzs : Marked s z ψ := marked_put.mpr (.inr hz')
      rw [hℓ z (marked_labels hzs)]
      exact hI.form z ψ hzs
  · intro e he
    rcases Multiset.mem_cons.mp he with rfl | he
    · show ℓ' x ≤ ℓ' y + 1; rw [hx', hy']; omega
    · have hes : e ∈ s.relations := he
      rw [hℓ _ (edge_labels hes).1, hℓ _ (edge_labels hes).2]
      exact hI.edge e hes
  · -- The new formula `y:a`, smaller than `x:□a`, guarantees that `x:□a` is false.
    intro e b hb F V hw hrel hsmall
    refine hI.hist e b hb F V hw (fun e he => hrel e (Multiset.mem_cons_of_mem he)) ?_
    intro z ψ hz hle
    rcases marked_put.mp hz with ⟨rfl, rfl⟩ | hz
    · have hna := hsmall y (false, a) (Multiset.mem_cons_self _ _)
        (by simp only [size] at hle ⊢; omega)
      exact fun hbox => hna (hbox y (by simp [hw]) (hrel ⟨z, y⟩ (Multiset.mem_cons_self _ _)))
    · refine hsmall z ψ ?_ hle
      obtain ⟨_ | _, B⟩ := ψ
      · exact Multiset.mem_cons_of_mem hz
      · exact hz
  · -- The cost of `x:□a` covers `y:a` and all the transmissions along the new edge.
    have e1 : work Φ s D ℓ = work Φ ⟨r, g, d⟩ D ℓ + cost Φ (ℓ x) (.box a) := work_put _ _ _ _ _ _
    have e2 : work Φ s D ℓ' = work Φ ⟨r, g, d⟩ D ℓ' + cost Φ (ℓ' x) (.box a) :=
      work_put _ _ _ _ _ _
    have e3 := work_congr (Φ := Φ) (D := D) hℓ
    have e4 : work Φ ⟨⟨x, y⟩ ::ₘ r, g, ⟨y, a⟩ ::ₘ d⟩ D ℓ' =
        work Φ ⟨⟨x, y⟩ ::ₘ r, g, d⟩ D ℓ' + cost Φ (ℓ' y) a :=
      work_put Φ y (false, a) ⟨⟨x, y⟩ ::ₘ r, g, d⟩ D ℓ'
    have e5 : work Φ ⟨⟨x, y⟩ ::ₘ r, g, d⟩ D ℓ' ≤
        work Φ ⟨r, g, d⟩ D ℓ' + ∑ b ∈ Φ, (1 + cost Φ (ℓ' y) b) := by
      unfold work
      have hsub : ((⟨x, y⟩ : RelAtom) ::ₘ r).toFinset ×ˢ Φ \ D ⊆
          (r.toFinset ×ˢ Φ \ D) ∪ ({(⟨x, y⟩ : RelAtom)} ×ˢ Φ) := by
        intro t ht
        simp only [Multiset.toFinset_cons, Finset.mem_sdiff, Finset.mem_product,
          Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at ht ⊢
        tauto
      have hle : transmissionWork Φ ((⟨x, y⟩ : RelAtom) ::ₘ r).toFinset D ℓ' ≤
          transmissionWork Φ r.toFinset D ℓ' + ∑ b ∈ Φ, (1 + cost Φ (ℓ' y) b) := by
        unfold transmissionWork
        refine (Finset.sum_le_sum_of_subset hsub).trans ?_
        have hui := Finset.sum_union_inter (s₁ := r.toFinset ×ˢ Φ \ D)
          (s₂ := {(⟨x, y⟩ : RelAtom)} ×ˢ Φ)
          (f := fun t => 1 + cost Φ (ℓ' t.1.target) t.2)
        have hprod : ∑ t ∈ {(⟨x, y⟩ : RelAtom)} ×ˢ Φ, (1 + cost Φ (ℓ' t.1.target) t.2) =
            ∑ b ∈ Φ, (1 + cost Φ (ℓ' y) b) := by
          rw [Finset.sum_product, Finset.sum_singleton]
        omega
      simp only at hle ⊢
      omega
    have e6 : cost Φ (ℓ x) (.box a) =
        1 + cost Φ (ℓ x - 1) a + ∑ b ∈ Φ, (1 + cost Φ (ℓ x - 1) b) := by
      have hlx : ℓ x = (ℓ x - 1) + 1 := by omega
      conv_lhs => rw [hlx]
      exact cost_box Φ (ℓ x - 1) a
    change work Φ ⟨⟨x, y⟩ ::ₘ r, g, ⟨y, a⟩ ::ₘ d⟩ D ℓ' < work Φ s D ℓ
    rw [hx'] at e2
    rw [hy'] at e4 e5
    omega

/-- Transmitting a true box along an edge for the first time preserves the
invariant, once the step is recorded, and decreases the measure. -/
-- HOL: no direct counterpart; termination argument for a box-left step.
theorem Invariant.transmit {Φ s x y b D ℓ} (hΦ : RuleClosed Φ)
    (hin : Marked s x (true, .box b)) (he : (⟨x, y⟩ : RelAtom) ∈ s.relations)
    (hnew : ((⟨x, y⟩ : RelAtom), b) ∉ D) (hI : Invariant Φ s D ℓ) :
    Invariant Φ (put y (true, b) s) (insert (⟨x, y⟩, b) D) ℓ ∧
      work Φ (put y (true, b) s) (insert (⟨x, y⟩, b) D) ℓ < work Φ s D ℓ := by
  have hform := hI.form x _ hin
  have hbΦ : b ∈ Φ := (hΦ _ hform.1).2 b rfl
  have hmd : modalDepth b + 1 ≤ ℓ x := hform.2
  have hedge : ℓ x ≤ ℓ y + 1 := hI.edge _ he
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro z ψ hz
    rcases marked_put.mp hz with ⟨rfl, rfl⟩ | hz
    · exact ⟨hbΦ, by show modalDepth b ≤ _; omega⟩
    · exact hI.form z ψ hz
  · intro e he'
    exact hI.edge e (by rwa [put_relations] at he')
  · intro e b' hb' F V hw hrel hsmall
    rcases Finset.mem_insert.mp hb' with heq | hb'
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact hsmall y (true, b') (marked_put.mpr (.inl ⟨rfl, rfl⟩)) le_rfl
    · exact hI.hist e b' hb' F V hw (by rwa [put_relations] at hrel)
        fun z ψ hz => hsmall z ψ (marked_put.mpr (.inr hz))
  · rw [work_put]
    have hmem : ((⟨x, y⟩ : RelAtom), b) ∈ (s.relations.toFinset ×ˢ Φ) \ D := by
      simp [he, hbΦ, hnew]
    have : transmissionWork Φ s.relations.toFinset (insert (⟨x, y⟩, b) D) ℓ +
        (1 + cost Φ (ℓ y) b) = transmissionWork Φ s.relations.toFinset D ℓ := by
      unfold transmissionWork
      rw [Finset.sdiff_insert]
      exact Finset.sum_erase_add _ _ hmem
    unfold work
    simp only
    omega

/-! ## Termination -/

/-- The guided search terminates from every state satisfying the invariant. -/
-- HOL: no direct counterpart; termination from the invariant.
theorem acc_of_invariant {Φ : Finset Form} (hΦ : RuleClosed Φ) :
    ∀ n s D ℓ, work Φ s D ℓ ≤ n → Invariant Φ s D ℓ →
      Acc (fun p s => ∃ ps, Repair s ps ∧ p ∈ ps) s := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro s D ℓ hn hI
  refine ⟨_, fun p ⟨ps, hstep, hp⟩ => ?_⟩
  cases hstep with
  | decompose x φ c hred _ =>
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hp
      obtain ⟨hI', hlt⟩ := hI.decompose hΦ hred hl
      exact IH _ (hlt.trans_le hn) _ D ℓ le_rfl hI'
  | close => simp at hp
  | witness r g d x y a fresh _ =>
      obtain rfl := List.mem_singleton.mp hp
      obtain ⟨ℓ', hI', hlt⟩ := hI.witness hΦ fresh
      exact IH _ (hlt.trans_le hn) _ D ℓ' le_rfl hI'
  | transmit s x y b he herr hb =>
      obtain rfl := List.mem_singleton.mp hp
      -- A smallest error is never due to a formula already transmitted.
      have hnew : ((⟨x, y⟩ : RelAtom), b) ∉ D := fun hD =>
        hb (hI.hist _ b hD _ _ rfl (fun _ he => he) fun z ψ hz hle =>
          herr.agrees hz (Nat.lt_succ_of_le hle))
      obtain ⟨hI', hlt⟩ := hI.transmit hΦ herr.error.1 he hnew
      exact IH _ (hlt.trans_le hn) _ _ ℓ le_rfl hI'

/-- The guided search terminates from every sequent, whatever smallest errors
are chosen along the way. -/
-- HOL: no direct counterpart; termination of the guided search.
theorem repair_wellFounded :
    WellFounded fun p s : Sequent => ∃ ps, Repair s ps ∧ p ∈ ps := by
  refine ⟨fun s => ?_⟩
  have hmem : ∀ x φ, Marked s x φ → φ.2 ∈ sequentClosure s := by
    rintro x ⟨_ | _, A⟩ h
    · exact mem_sequentClosure_right (φ := ⟨x, A⟩) h
    · exact mem_sequentClosure_left (φ := ⟨x, A⟩) h
  -- All labels start at the maximal modal depth of the formulas of `s`.
  refine acc_of_invariant (ruleClosed_sequentClosure s) _ s ∅
    (fun _ => (sequentClosure s).sup modalDepth) le_rfl ⟨?_, ?_, ?_⟩
  · exact fun x φ h => ⟨hmem x φ h, Finset.le_sup (hmem x φ h)⟩
  · intro e _; exact Nat.le_succ _
  · intro e b hb; simp at hb

/-! ## The normal form -/

/-- Every labelled sequent has a finite open derivation in K all of whose open
leaves are refuted by their own candidate countermodels. -/
-- HOL: no direct counterpart; finite open derivation whose open leaves are countermodels.
theorem normal_form (s : Sequent) : Cover (back K) {L | SelfRefuting L} s := by
  induction s using repair_wellFounded.induction with
  | _ s ih =>
      by_cases h : SelfRefuting s
      · exact .hole h
      · obtain ⟨ps, hstep⟩ := exists_repair h
        exact .step hstep.back fun p hp => ih p ⟨ps, hstep, hp⟩

/-- A `Cover` can be turned into a raw proof tree whose open leaves lie in the
given set, provided that the calculus has no rule called `"open"`. -/
-- HOL: no direct counterpart; from abstract open derivations to raw proof trees.
theorem exists_tree_of_cover {C : Calculus} {U : Set Sequent} {s : Sequent}
    (h : Cover (back C) U s) :
    ∃ t, Labelled.Valid (withOpen C) t ∧ t.conclusion = s ∧
      ((∀ args ps s, ¬C "open" args ps s) → ∀ L ∈ openLeaves t, L ∈ U) := by
  induction h with
  | @hole s h =>
      refine ⟨.node s ⟨"open", []⟩ [], .node (.inr ⟨rfl, .intro s⟩) (by simp), rfl, fun _ => ?_⟩
      intro L hL
      rcases mem_openLeaves_node.mp hL with ⟨_, rfl⟩ | ⟨d, hd, _⟩
      · exact h
      · simp at hd
  | @step s ps hstep kids ih =>
      obtain ⟨rule, hstep⟩ := hstep
      have : ∃ ds : List ProofTree, ds.map ProofTree.conclusion = ps ∧
          ∀ d ∈ ds, Labelled.Valid (withOpen C) d ∧
            ((∀ args ps s, ¬C "open" args ps s) → ∀ L ∈ openLeaves d, L ∈ U) := by
        clear hstep kids
        induction ps with
        | nil => exact ⟨[], rfl, by simp⟩
        | cons p ps ihps =>
            obtain ⟨t, ht, rfl, hU⟩ := ih p (by simp)
            obtain ⟨ds, rfl, hds⟩ := ihps fun q hq => ih q (by simp [hq])
            exact ⟨t :: ds, rfl, by simpa using ⟨⟨ht, hU⟩, hds⟩⟩
      obtain ⟨ds, rfl, hds⟩ := this
      refine ⟨.node s rule ds, .node (.inl hstep) fun d hd => (hds d hd).1, rfl, fun hno => ?_⟩
      intro L hL
      rcases mem_openLeaves_node.mp hL with ⟨hname, _⟩ | ⟨d, hd, hL⟩
      · have : C rule.name rule.arguments _ s := hstep
        rw [hname] at this
        exact (hno _ _ _ this).elim
      · exact (hds d hd).2 hno L hL

/-- No rule of K is called `"open"`. -/
-- HOL: no direct counterpart; side condition of `exists_tree_of_cover`, for K.
theorem K_has_no_open : ∀ args ps s, ¬K "open" args ps s := by
  intro args ps s h
  simp [K, standardCalculus, propositionalCalculus, Calculus.unions, Calculus.union,
    Calculus.singleton, Calculus.empty] at h

/-- The normal form as a raw proof tree. Each open leaf gives a countermodel of
the root, and there are no open leaves iff the sequent is derivable in K. -/
-- HOL: no direct counterpart; normal form in terms of raw proof trees.
theorem normal_form_tree (s : Sequent) :
    ∃ t, Labelled.Valid (withOpen K) t ∧ t.conclusion = s ∧
      (∀ L ∈ openLeaves t, SelfRefuting L ∧
        s.Counterexample (candidateFrame L) (candidateVal L) id) ∧
      (openLeaves t = [] ↔ Derivable K s) := by
  obtain ⟨t, ht, rfl, hU⟩ := exists_tree_of_cover (normal_form s)
  have hself : ∀ L ∈ openLeaves t, SelfRefuting L := hU K_has_no_open
  refine ⟨t, ht, rfl, fun L hL => ⟨hself L hL, root_refuted_of_leaf ht hL (hself L hL)⟩, ?_⟩
  constructor
  · exact fun h => ⟨t, valid_of_closed ht h, rfl⟩
  · intro hd
    refine List.eq_nil_iff_forall_not_mem.mpr fun L hL => ?_
    exact K_derivable_sound (frame := candidateFrame L) hd (candidateVal L) id
      (fun _ => trivial) (root_refuted_of_leaf ht hL (hself L hL))

end HOLMS.OpenDerivations
