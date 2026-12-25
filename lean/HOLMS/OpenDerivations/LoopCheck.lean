import HOLMS.OpenDerivations.Finished
import HOLMS.OpenDerivations.NormalForm

/-!
# Search with a loop check

`Mode.Useful m` is a proof search for the six logics of `Information`. A rule is
applied only if it contributes something new; in particular, a false `□a` at `x`
gets a new label only if the pair formed by what `x` sends and by `a` is not served
by a label already present (`Mode.Served`).

* `Mode.exists_useful`: if the candidate of a leaf is not a countermodel, some step
  is useful.
* `Mode.useful_wellFounded`: useful steps terminate from every sequent, in whatever
  order they are made. No agenda and no fairness condition is needed.
* `Mode.HasRules.normal_form`: every sequent has a finite open derivation whose open
  leaves are all refuted by their candidates. The number of labels is bounded in
  terms of the boxes of the sequent (`Mode.bound`).

Termination has a simple reason. The premises of a useful step have at least the
information of its conclusion (`Refines`), so a pair that has been served remains
served. There are finitely many pairs, hence finitely many new labels. Between a
new label and the next, only finitely many formulas can be delivered, edges
recorded, and formulas decomposed.

For K the search of `Guided` needs no loop check, but it must always repair a
smallest error.

This module is a Lean-specific development. The HOL Light procedures for K4 and S4
use the same loop check (`gen_decid.ml`); its termination is proved only here.
-/

namespace HOLMS.OpenDerivations
open HOLMS.Labelled

/-! ## Useful steps -/

/-- The edge `e` follows from the recorded edges by one application of a frame
condition of the logic. -/
-- HOL: no direct counterpart; instances of reflexivity and transitivity.
def Mode.Implies (m : Mode) (L : Sequent) (e : RelAtom) : Prop :=
  (m.refl ∧ e.source = e.target ∧ e.source ∈ L.labels) ∨
    (m.Trans ∧ ∃ y, ⟨e.source, y⟩ ∈ L.relations ∧ ⟨y, e.target⟩ ∈ L.relations)

/-- The ends of an implied edge are labels of the sequent. -/
-- HOL: no direct counterpart; the relational rules add no label.
theorem Mode.Implies.labels {m : Mode} {L : Sequent} {e} (h : m.Implies L e) :
    e.source ∈ L.labels ∧ e.target ∈ L.labels := by
  rcases h with ⟨_, he, hx⟩ | ⟨_, y, h1, h2⟩
  · exact ⟨hx, he ▸ hx⟩
  · exact ⟨(edge_labels h1).1, (edge_labels h2).2⟩

/-- The rule applications that contribute something new. -/
-- HOL: no direct counterpart; steps of the search with a loop check.
inductive Mode.Useful (m : Mode) : Sequent → List Sequent → Prop
  -- A propositional rule decomposes any formula.
  -- HOL: no direct counterpart; propositional step.
  | decompose (x φ c) (h : Decomposable φ.2) :
      Useful m (put x φ c) ((pieces φ).map fun l => putAll x l c)
  -- An atom is on both sides: the leaf is closed.
  -- HOL: no direct counterpart; closing step.
  | close (L x p) (h1 : Marked L x (true, .atom p)) (h2 : Marked L x (false, .atom p)) :
      Useful m L []
  -- A frame condition gives an edge that is not recorded yet.
  -- HOL: no direct counterpart; relational step.
  | record (L : Sequent) (e : RelAtom) (h : m.Implies L e) (hnew : e ∉ L.relations) :
      Useful m L [⟨e ::ₘ L.relations, L.left, L.right⟩]
  -- A true box is transmitted along an edge, unless its scope is already supported there.
  -- HOL: no direct counterpart; box-left step.
  | transmit (L : Sequent) (x y b) (h1 : ⟨x, y⟩ ∈ L.relations) (h2 : Marked L x (true, .box b))
      (hnew : ¬Supported L y (true, b)) : Useful m L [put y (true, b) L]
  -- A false box gets a new successor, unless its pair is already served.
  -- HOL: labelled analogue of `MATCH_BOX_RIGHT_LOOP_TAC` (`gen_decid.ml`), for K4 and S4.
  | witness (r g d) (x y a) (hy : y = (Sequent.mk r g (⟨x, .box a⟩ ::ₘ d)).fresh)
      (hnew : ¬m.Served ⟨r, g, ⟨x, .box a⟩ ::ₘ d⟩
        ((supported ⟨r, g, ⟨x, .box a⟩ ::ₘ d⟩).sent m x) a) :
      Useful m ⟨r, g, ⟨x, .box a⟩ ::ₘ d⟩
        [⟨⟨x, y⟩ ::ₘ r, guardAt m.guard y a + g, ⟨y, a⟩ ::ₘ d⟩]

/-- The calculus has all the rules that useful steps apply. -/
-- HOL: no direct counterpart; rules required by the search.
structure Mode.HasRules (m : Mode) (C : Calculus) : Prop where
  /-- Propositional rules, initial sequents, and the rules for box. -/
  -- HOL: no direct counterpart; rules that act on formulas.
  reduce : ∀ {t s ps}, GuardedReduction m.guard t s ps → back C s ps
  /-- Relational rules. -/
  -- HOL: no direct counterpart; rules that act on edges.
  record : ∀ {s e}, m.Implies s e → back C s [⟨e ::ₘ s.relations, s.left, s.right⟩]

namespace Mode.Useful
variable {m : Mode} {L : Sequent} {ps : List Sequent}

/-- A useful step is either a guarded reduction or the addition of an edge. -/
-- HOL: no direct counterpart; classification of the useful steps.
theorem reduction_or_record (h : m.Useful L ps) : (∃ t, GuardedReduction m.guard t L ps) ∨
    ∃ e, m.Implies L e ∧ ps = [⟨e ::ₘ L.relations, L.left, L.right⟩] := by
  cases h with
  | decompose x φ c h =>
      obtain ⟨t, ht, hne⟩ := decompose_reduction x φ h c
      exact .inl ⟨t, .base ht hne⟩
  | close L x p h1 h2 =>
      obtain ⟨r, g, d⟩ := L
      obtain ⟨g', rfl⟩ := Multiset.exists_cons_of_mem h1
      obtain ⟨d', rfl⟩ := Multiset.exists_cons_of_mem h2
      exact .inl ⟨_, .base (.identity r g' d' x (.atom p)) (by simp)⟩
  | record L e h _ => exact .inr ⟨e, h, rfl⟩
  | transmit L x y b h1 h2 _ =>
      obtain ⟨r, g, d⟩ := L
      obtain ⟨g', hg⟩ := Multiset.exists_cons_of_mem h2
      obtain ⟨r', rfl⟩ := Multiset.exists_cons_of_mem h1
      obtain rfl : g = _ := hg
      exact .inl ⟨_, .base (.boxLeft r' g' d x y b) (by simp)⟩
  | witness r g d x y a hy _ =>
      exact .inl ⟨_, .guard r g d x y a (hy ▸ Sequent.fresh_not_mem _)⟩

/-- Useful steps are steps of the calculus. -/
-- HOL: no direct counterpart; the search follows the rules of the calculus.
theorem back {C : Calculus} (hC : m.HasRules C) (h : m.Useful L ps) : back C L ps := by
  rcases h.reduction_or_record with ⟨t, ht⟩ | ⟨e, he, rfl⟩
  · exact hC.reduce ht
  · exact hC.record he

/-- Useful steps preserve polarities. -/
-- HOL: no direct counterpart; invariance of the polarities along the search.
theorem within {P N : Set Form} (hPN : Polar m.guard P N) {p} (h : m.Useful L ps) (hp : p ∈ ps)
    (hL : Within P N L) : Within P N p := by
  rcases h.reduction_or_record with ⟨t, ht⟩ | ⟨e, _, rfl⟩
  · exact ht.within hPN hp hL
  · obtain rfl := List.mem_singleton.mp hp
    exact hL

end Mode.Useful

/-! ## The search never gets stuck -/

/-- The recorded edges lead from labels to labels. -/
-- HOL: no direct counterpart; labels reached by the recorded edges.
theorem flow_labels {m : Mode} {L : Sequent} {x y} (h : (supported L).Flow m x y)
    (hx : x ∈ L.labels) : y ∈ L.labels := by
  induction h with
  | edge he => exact (edge_labels he).2
  | refl => exact hx
  | trans _ _ _ ih1 ih2 => exact ih2 (ih1 hx)

/-- If the candidate of a leaf is not a countermodel, some step is useful. -/
-- HOL: no direct counterpart; the search with a loop check never gets stuck.
theorem Mode.exists_useful {m : Mode} {L : Sequent} (h : ¬m.SelfRefuting L) :
    ∃ ps, m.Useful L ps := by
  by_contra hno
  push Not at hno
  -- All the edges implied by the frame conditions are recorded.
  have closed : ∀ {x y}, (supported L).Flow m x y → x ∈ L.labels → ⟨x, y⟩ ∈ L.relations := by
    intro x y hf
    induction hf with
    | edge he => exact fun _ => he
    | refl hr x => exact fun hx => by_contra (hno _ <| .record L ⟨x, x⟩ (.inl ⟨hr, rfl, hx⟩) ·)
    | @trans ht x y z h1 _ ih1 ih2 =>
        exact fun hx => by_contra
          (hno _ <| .record L ⟨x, z⟩ (.inr ⟨ht, y, ih1 hx, ih2 (flow_labels h1 hx)⟩) ·)
  refine h (Mode.Finished.selfRefuting ⟨?_, ?_, ?_, ?_⟩)
  · intro x φ hm hd
    obtain ⟨c, rfl⟩ := exists_put hm
    exact hno _ (.decompose x φ c hd)
  · exact fun x p h1 h2 => hno _ (.close L x p h1 h2)
  · rintro y b ⟨w, hwy, hb⟩
    have hb : Marked L w (true, .box b) := supported_box.mp hb
    exact by_contra (hno _ <| .transmit L w y b (closed hwy (marked_labels hb)) hb ·)
  · intro x a hm
    obtain ⟨r, g, d⟩ := L
    obtain ⟨d', rfl⟩ := Multiset.exists_cons_of_mem hm
    exact by_contra (hno _ <| .witness r g d' x _ a rfl ·)

/-! ## Premises have at least the information of the conclusion -/

/-- The sequent `p` has at least the information of `L`. -/
-- HOL: no direct counterpart; growth of information along the search.
structure Refines (L p : Sequent) : Prop where
  /-- Edges are kept. -/
  -- HOL: no direct counterpart; relational clause.
  edges : ∀ e ∈ L.relations, e ∈ p.relations
  /-- Formulas are kept or replaced by others that guarantee them. -/
  -- HOL: no direct counterpart; clause for formulas.
  marks : ∀ x φ, Marked L x φ → Supported p x φ

namespace Refines
variable {L p : Sequent}

/-- Supported marks stay supported. -/
-- HOL: no direct counterpart; monotonicity of `Supported`.
theorem supported (h : Refines L p) {x φ} (hφ : Supported L x φ) : Supported p x φ := by
  induction hφ with
  | mark hm => exact h.marks _ _ hm
  | pieces hd hl _ ih => exact .pieces hd hl ih
  | succ he _ ih => exact .succ (h.edges _ he) ih

/-- The recorded edges still lead where they did. -/
-- HOL: no direct counterpart; monotonicity of `Signed.Flow`.
theorem flow (h : Refines L p) {m : Mode} {x y}
    (hf : (OpenDerivations.supported L).Flow m x y) :
    (OpenDerivations.supported p).Flow m x y := by
  induction hf with
  | edge he => exact .edge (h.edges _ he)
  | refl hr x => exact .refl hr x
  | trans ht _ _ ih1 ih2 => exact .trans ht ih1 ih2

/-- What has been received stays received. -/
-- HOL: no direct counterpart; monotonicity of `Signed.received`.
theorem received (h : Refines L p) (m : Mode) (y) :
    (OpenDerivations.supported L).received m y ⊆ (OpenDerivations.supported p).received m y :=
  fun _ ⟨w, hw, hb⟩ => ⟨w, h.flow hw, h.supported hb⟩

/-- What a label sends can only grow. -/
-- HOL: no direct counterpart; monotonicity of `Signed.sent`.
theorem sent (h : Refines L p) (m : Mode) (x) :
    (OpenDerivations.supported L).sent m x ⊆ (OpenDerivations.supported p).sent m x :=
  fun _ ⟨w, hw, hb⟩ => ⟨w, hw.imp_right fun hw => ⟨hw.1, h.flow hw.2⟩, h.supported hb⟩

/-- A pair that has been served remains served. -/
-- HOL: no direct counterpart; monotonicity of `Mode.Served`.
theorem served (h : Refines L p) {m : Mode} {C a} (hs : m.Served L C a) : m.Served p C a :=
  let ⟨x, y, he, hC, ha, hg⟩ := hs
  ⟨x, y, h.edges _ he, hC.trans (h.received m y), h.supported ha,
    fun c hc => h.sent m y (hg c hc)⟩

end Refines

/-- The premises of a useful step have at least the information of its conclusion. -/
-- HOL: no direct counterpart; growth of information in a single step.
theorem Mode.Useful.refines {m : Mode} {L p ps} (h : m.Useful L ps) (hp : p ∈ ps) :
    Refines L p := by
  cases h with
  | decompose x φ c hd =>
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hp
      refine ⟨fun e he => by rwa [putAll_relations, ← put_relations x φ c], fun y ψ hy => ?_⟩
      rcases marked_put.mp hy with ⟨rfl, rfl⟩ | hy
      · exact .pieces hd hl fun ψ hψ => .mark (marked_putAll.mpr (.inl ⟨rfl, hψ⟩))
      · exact .mark (marked_putAll.mpr (.inr hy))
  | close => simp at hp
  | record L e _ _ =>
      obtain rfl := List.mem_singleton.mp hp
      exact ⟨fun _ he => Multiset.mem_cons_of_mem he,
        fun z ψ hz => .mark (by obtain ⟨_ | _, A⟩ := ψ <;> exact hz)⟩
  | transmit L x y b _ _ _ =>
      obtain rfl := List.mem_singleton.mp hp
      exact ⟨fun e he => by rwa [put_relations],
        fun z ψ hz => .mark (marked_put.mpr (.inr hz))⟩
  | witness r g d x y a _ _ =>
      obtain rfl := List.mem_singleton.mp hp
      refine ⟨fun e he => Multiset.mem_cons_of_mem he, fun z ψ hz => ?_⟩
      obtain ⟨_ | _, A⟩ := ψ
      · rcases Multiset.mem_cons.mp hz with h | h
        · obtain ⟨rfl, rfl⟩ := LFormula.mk.inj h
          exact .succ (Multiset.mem_cons_self _ _) (.mark (Multiset.mem_cons_self _ _))
        · exact .mark (Multiset.mem_cons_of_mem h)
      · exact .mark (Multiset.mem_add.mpr (.inr hz))

/-! ## What is left to do

`P` and `N` are finite sets that contain all the formulas that can occur on the
left and on the right.
-/

/-- The scopes of the boxes of a set of formulas. -/
-- HOL: no direct counterpart; finite version of `{a | □a ∈ Φ}`.
def boxed (Φ : Finset Form) : Finset Form :=
  Φ.biUnion fun | .box a => {a} | _ => ∅

/-- Membership in `boxed`. -/
-- HOL: no direct counterpart; membership lemma for `boxed`.
theorem mem_boxed {Φ : Finset Form} {a : Form} : a ∈ boxed Φ ↔ .box a ∈ Φ := by
  simp only [boxed, Finset.mem_biUnion]
  constructor
  · rintro ⟨B, hB, h⟩
    cases B <;> simp at h
    subst h; exact hB
  · exact fun h => ⟨.box a, h, by simp⟩

/-- Cost of the propositional rules still to be applied. Boxes cost nothing. -/
-- HOL: no direct counterpart; last component of the rank.
def propositionalWork (L : Sequent) : ℕ := work ∅ L ∅ fun _ => 0

section
open Classical

/-- The pairs that are not served yet: what a label may send, and the scope of a box
that may be false. -/
-- HOL: no direct counterpart; first component of the rank.
noncomputable def Mode.unserved (m : Mode) (P N : Finset Form) (L : Sequent) :
    Finset (Finset Form × Form) :=
  ((boxed P).powerset ×ˢ boxed N).filter fun q => ¬m.Served L ↑q.1 q.2

/-- The formulas that are not yet true at some label. -/
-- HOL: no direct counterpart; second component of the rank.
noncomputable def undelivered (P : Finset Form) (L : Sequent) : Finset (Label × Form) :=
  (L.labels ×ˢ P).filter fun q => ¬Supported L q.1 (true, q.2)

/-- The edges that are not recorded yet. -/
-- HOL: no direct counterpart; part of the last component of the rank.
noncomputable def unrecorded (L : Sequent) : Finset (Label × Label) :=
  (L.labels ×ˢ L.labels).filter fun q => ⟨q.1, q.2⟩ ∉ L.relations

/-- What is left to do, in lexicographic order. New labels are created to serve
pairs; then formulas are delivered; edges and propositional rules come last. -/
-- HOL: no direct counterpart; termination measure of the search with a loop check.
noncomputable def Mode.rank (m : Mode) (P N : Finset Form) (L : Sequent) : ℕ ×ₗ ℕ ×ₗ ℕ :=
  toLex ((m.unserved P N L).card,
    toLex ((undelivered P L).card, (unrecorded L).card + propositionalWork L))

namespace Refines
variable {L p : Sequent}

/-- No new pair becomes unserved. -/
-- HOL: no direct counterpart; monotonicity of `Mode.unserved`.
theorem unserved_subset (h : Refines L p) (m : Mode) (P N) :
    m.unserved P N p ⊆ m.unserved P N L := by
  intro q hq
  simp only [Mode.unserved, Finset.mem_filter] at hq ⊢
  exact ⟨hq.1, fun hs => hq.2 (h.served hs)⟩

/-- If no label is added, no new formula becomes undelivered. -/
-- HOL: no direct counterpart; monotonicity of `undelivered`.
theorem undelivered_subset (h : Refines L p) (hl : p.labels ⊆ L.labels) (P) :
    undelivered P p ⊆ undelivered P L := by
  intro q hq
  simp only [undelivered, Finset.mem_filter, Finset.mem_product] at hq ⊢
  exact ⟨⟨hl hq.1.1, hq.1.2⟩, fun hs => hq.2 (h.supported hs)⟩

/-- If no label is added, no new edge becomes unrecorded. -/
-- HOL: no direct counterpart; monotonicity of `unrecorded`.
theorem unrecorded_subset (h : Refines L p) (hl : p.labels ⊆ L.labels) :
    unrecorded p ⊆ unrecorded L := by
  intro q hq
  simp only [unrecorded, Finset.mem_filter, Finset.mem_product] at hq ⊢
  exact ⟨⟨hl hq.1.1, hl hq.1.2⟩, fun hs => hq.2 (h.edges _ hs)⟩

end Refines

/-- To bound the labels of a sequent, it is enough to look at the ends of its edges
and at the labels of its formulas. -/
-- HOL: no direct counterpart; elimination principle for `Sequent.labels`.
theorem labels_subset {s : Sequent} {S : Finset Label}
    (h : ∀ e ∈ s.relations, e.source ∈ S ∧ e.target ∈ S) (h' : ∀ x φ, Marked s x φ → x ∈ S) :
    s.labels ⊆ S := by
  intro l hl
  simp only [Sequent.labels, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image,
    Multiset.mem_toFinset, Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with (⟨e, he, rfl | rfl⟩ | ⟨φ, hφ, rfl⟩) | ⟨φ, hφ, rfl⟩
  · exact (h e he).1
  · exact (h e he).2
  · exact h' _ (true, φ.formula) hφ
  · exact h' _ (false, φ.formula) hφ

namespace Mode.Useful
variable {m : Mode} {L p : Sequent} {ps : List Sequent} {P N : Finset Form}

/-- A useful step that adds no label delivers a formula, records an edge, or
decomposes a formula. The other steps add one label and serve a pair. -/
-- HOL: no direct counterpart; effect of a step on the components of the rank.
theorem progress (hPN : Polar m.guard P N) (h : m.Useful L ps) (hp : p ∈ ps)
    (hL : Within P N L) :
    (p.labels ⊆ L.labels ∧ ((undelivered P p).card < (undelivered P L).card ∨
        (unrecorded p).card + propositionalWork p < (unrecorded L).card + propositionalWork L)) ∨
      (p.fresh ≤ L.fresh + 1 ∧ (m.unserved P N p).card < (m.unserved P N L).card) := by
  have hr := h.refines hp
  cases h with
  | decompose x φ c hd =>
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hp
      have hlab : (putAll x l c).labels ⊆ (put x φ c).labels := by
        refine labels_subset (fun e he => edge_labels
          (by rwa [put_relations, ← putAll_relations x l c])) fun y ψ hy => ?_
        rcases marked_putAll.mp hy with ⟨rfl, _⟩ | hy
        · exact marked_labels (marked_put.mpr (.inl ⟨rfl, rfl⟩))
        · exact marked_labels (marked_put.mpr (.inr hy))
      refine .inl ⟨hlab, .inr ?_⟩
      have h1 := Finset.card_le_card (hr.unrecorded_subset hlab)
      have h2 := pieces_cheaper φ hd ∅ 0 l hl
      unfold propositionalWork
      rw [work_putAll, work_put]
      omega
  | close => simp at hp
  | record L e he hnew =>
      obtain rfl := List.mem_singleton.mp hp
      have hlab : (⟨e ::ₘ L.relations, L.left, L.right⟩ : Sequent).labels ⊆ L.labels := by
        refine labels_subset (fun e' he' => ?_) fun y ψ hy =>
          marked_labels (φ := ψ) (by obtain ⟨_ | _, A⟩ := ψ <;> exact hy)
        rcases Multiset.mem_cons.mp he' with rfl | he'
        · exact he.labels
        · exact edge_labels he'
      refine .inl ⟨hlab, .inr ?_⟩
      have h1 := Finset.card_lt_card ((Finset.ssubset_iff_of_subset
        (hr.unrecorded_subset hlab)).mpr ⟨(e.source, e.target),
          by simp [unrecorded, he.labels, hnew], by simp [unrecorded]⟩)
      have h2 : propositionalWork ⟨e ::ₘ L.relations, L.left, L.right⟩ = propositionalWork L := by
        simp [propositionalWork, work, transmissionWork]
      omega
  | transmit L x y b h1 h2 hnew =>
      obtain rfl := List.mem_singleton.mp hp
      have hy : y ∈ L.labels := (edge_labels h1).2
      have hb : b ∈ P := hPN.boxP b (hL.1 _ h2)
      have hlab : (put y (true, b) L).labels ⊆ L.labels := by
        refine labels_subset (fun e he => edge_labels (by rwa [put_relations] at he))
          fun z ψ hz => ?_
        rcases marked_put.mp hz with ⟨rfl, _⟩ | hz
        · exact hy
        · exact marked_labels hz
      have hnow : Supported (put y (true, b) L) y (true, b) :=
        .mark (marked_put.mpr (.inl ⟨rfl, rfl⟩))
      exact .inl ⟨hlab, .inl (Finset.card_lt_card ((Finset.ssubset_iff_of_subset
        (hr.undelivered_subset hlab P)).mpr ⟨(y, b), by simp [undelivered, hy, hb, hnew],
          by simp [undelivered, hnow]⟩))⟩
  | witness r g d x y a hy hnew =>
      obtain rfl := List.mem_singleton.mp hp
      set L : Sequent := ⟨r, g, ⟨x, .box a⟩ ::ₘ d⟩ with hL'
      set p : Sequent := ⟨⟨x, y⟩ ::ₘ r, guardAt m.guard y a + g, ⟨y, a⟩ ::ₘ d⟩ with hp'
      have hm : Marked L x (false, .box a) := Multiset.mem_cons_self _ _
      have hxy : (⟨x, y⟩ : RelAtom) ∈ p.relations := Multiset.mem_cons_self _ _
      refine .inr ⟨?_, ?_⟩
      · have hlab : p.labels ⊆ insert y L.labels := by
          refine labels_subset (fun e he => ?_) fun z ψ hz => ?_
          · rcases Multiset.mem_cons.mp he with rfl | he
            · exact ⟨Finset.mem_insert_of_mem (marked_labels hm), Finset.mem_insert_self _ _⟩
            · have he := edge_labels (s := L) he
              exact ⟨Finset.mem_insert_of_mem he.1, Finset.mem_insert_of_mem he.2⟩
          · obtain ⟨_ | _, A⟩ := ψ
            · rcases Multiset.mem_cons.mp hz with h | h
              · exact Finset.mem_insert.mpr (.inl (congrArg LFormula.label h))
              · exact Finset.mem_insert_of_mem (marked_labels (s := L) (φ := (false, A))
                  (Multiset.mem_cons_of_mem h))
            · rcases Multiset.mem_add.mp hz with h | h
              · exact Finset.mem_insert.mpr (.inl (mem_guardAt.mp h).1)
              · exact Finset.mem_insert_of_mem (marked_labels (s := L) (φ := (true, A)) h)
        refine Nat.succ_le_succ (Finset.sup_le fun z hz => ?_)
        rcases Finset.mem_insert.mp (hlab hz) with rfl | hz
        · exact hy.le
        · exact (lt_fresh hz).le
      · -- The new label serves the pair formed by what `x` sends, as a finite set, and `a`.
        have hD : (↑((boxed P).filter (· ∈ (supported L).sent m x)) : Set Form) =
            (supported L).sent m x := by
          ext b
          simpa using fun ⟨w, _, hb⟩ => mem_boxed.mpr (hL.1 _ (supported_box.mp hb))
        have hserved : m.Served p ((supported L).sent m x) a := by
          refine ⟨x, y, hxy, ?_, .mark (Multiset.mem_cons_self _ _), fun c hc => ?_⟩
          · exact (hr.sent m x).trans (Signed.Flow.edge hxy).sent_subset
          · exact Signed.box_mem_sent
              (.mark (Multiset.mem_add.mpr (.inl (mem_guardAt.mpr ⟨rfl, hc⟩))))
        refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset
          (hr.unserved_subset m P N)).mpr
            ⟨((boxed P).filter (· ∈ (supported L).sent m x), a), ?_, ?_⟩)
        · simp only [Mode.unserved, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset]
          exact ⟨⟨Finset.filter_subset _ _, mem_boxed.mpr (hL.2 _ hm)⟩, by rwa [hD]⟩
        · simp only [Mode.unserved, Finset.mem_filter, not_and, not_not]
          exact fun _ => by rwa [hD]

/-- Useful steps decrease the rank. -/
-- HOL: no direct counterpart; termination argument for a single step.
theorem rank_lt (hPN : Polar m.guard P N) (h : m.Useful L ps) (hp : p ∈ ps)
    (hL : Within P N L) : m.rank P N p < m.rank P N L := by
  have hr := h.refines hp
  have h1 := Finset.card_le_card (hr.unserved_subset m P N)
  simp only [Mode.rank, Prod.Lex.toLex_lt_toLex]
  rcases h.progress hPN hp hL with ⟨hl, h⟩ | ⟨_, h⟩
  · have h2 := Finset.card_le_card (hr.undelivered_subset hl P)
    omega
  · exact .inl h

/-- A label is added only when a pair gets served. -/
-- HOL: no direct counterpart; bound for the labels created by the search.
theorem fresh_le (hPN : Polar m.guard P N) (h : m.Useful L ps) (hp : p ∈ ps)
    (hL : Within P N L) :
    p.fresh + (m.unserved P N p).card ≤ L.fresh + (m.unserved P N L).card := by
  have h1 := Finset.card_le_card ((h.refines hp).unserved_subset m P N)
  rcases h.progress hPN hp hL with ⟨hl, _⟩ | ⟨h2, h3⟩
  · exact Nat.add_le_add (Nat.succ_le_succ (Finset.sup_mono hl)) h1
  · refine (Nat.add_le_add_right h2 _).trans ?_
    rw [Nat.add_assoc]; exact Nat.add_le_add_left (by omega) _

end Mode.Useful

end

/-! ## The formulas of a search -/

/-- The guards of Grz and their scopes. -/
-- HOL: no direct counterpart; finite version of the guards in `grzLeft`.
def grzGuards (Φ : Finset Form) : Finset Form :=
  (boxed Φ).image (fun a => .imp a (.box a)) ∪ (boxed Φ).image fun a => .box (.imp a (.box a))

/-- The formulas that can occur on the left in a search starting from `s`. On the
right only the formulas of `sequentClosure s` can occur. -/
-- HOL: no direct counterpart; bound for the antecedents of a proof search.
def Mode.leftClosure (m : Mode) (s : Sequent) : Finset Form :=
  match m.shape, m.refl with
  | .strict, true => sequentClosure s ∪ grzGuards (sequentClosure s)
  | _, _ => sequentClosure s

/-- The search starting from `s` never leaves the prescribed sets of formulas. -/
-- HOL: no direct counterpart; polarities of the search, for the six logics.
theorem Mode.polar (m : Mode) (s : Sequent) :
    Polar m.guard (m.leftClosure s) (sequentClosure s) ∧
      Within (m.leftClosure s) (sequentClosure s) s := by
  have hΦ := ruleClosed_sequentClosure s
  have hs := within_sequentClosure s
  have plain := polar_of_ruleClosed (G := noGuard) hΦ (by simp [noGuard])
  obtain ⟨_ | _, _ | _ | _⟩ := m
  · exact ⟨plain, hs⟩
  · exact ⟨plain, hs⟩
  · exact ⟨polar_of_ruleClosed (G := loeb) hΦ (by simp [loeb]), hs⟩
  · exact ⟨plain, hs⟩
  · exact ⟨plain, hs⟩
  · have h : (↑(sequentClosure s ∪ grzGuards (sequentClosure s)) : Set Form) =
        grzLeft (sequentClosure s) := by
      ext A
      simp only [grzGuards, grzLeft, Finset.coe_union, Finset.coe_image, Set.mem_union,
        Finset.mem_coe, Set.mem_image, mem_boxed, Set.mem_ofPred_eq]
      constructor
      · rintro (h | ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
        · exact .inl h
        · exact .inr ⟨a, ha, .inl rfl⟩
        · exact .inr ⟨a, ha, .inr rfl⟩
      · rintro (h | ⟨a, ha, rfl | rfl⟩)
        · exact .inl h
        · exact .inr (.inl ⟨a, ha, rfl⟩)
        · exact .inr (.inr ⟨a, ha, rfl⟩)
    change Polar grz ↑(sequentClosure s ∪ grzGuards (sequentClosure s)) _ ∧
      Within ↑(sequentClosure s ∪ grzGuards (sequentClosure s)) _ _
    rw [h]
    exact ⟨polar_grz hΦ, fun φ hφ => .inl (hs.1 φ hφ), hs.2⟩

/-- The number of boxes among the formulas that the rules can produce from `s`. -/
-- HOL: no direct counterpart; parameter of the bound on countermodels.
def boxCount (s : Sequent) : ℕ := (boxed (sequentClosure s)).card

/-- A bound for the labels of a search that starts from `s`: those of `s`, and one for
each pair that may have to be served. -/
-- HOL: no direct counterpart; bound on the size of countermodels.
def Mode.bound (m : Mode) (s : Sequent) : ℕ :=
  s.fresh + 2 ^ (boxed (m.leftClosure s)).card * boxCount s

/-- The bound in terms of the number of boxes, for the logics other than Grz. -/
-- HOL: no direct counterpart; explicit form of `Mode.bound`.
theorem Mode.bound_eq {m : Mode} (h : ¬(m.Strict ∧ m.refl)) (s : Sequent) :
    m.bound s = s.fresh + 2 ^ boxCount s * boxCount s := by
  obtain ⟨_ | _, _ | _ | _⟩ := m <;> first | rfl | exact (h ⟨rfl, rfl⟩).elim

/-- The bound in terms of the number of boxes, for all the six logics. -/
-- HOL: no direct counterpart; explicit form of `Mode.bound`, including Grz.
theorem Mode.bound_le (m : Mode) (s : Sequent) :
    m.bound s ≤ s.fresh + 4 ^ boxCount s * boxCount s := by
  have hcard : (boxed (m.leftClosure s)).card ≤ 2 * boxCount s := by
    by_cases h : m.Strict ∧ m.refl
    · obtain ⟨_, sh⟩ := m
      obtain ⟨rfl, rfl⟩ : sh = .strict ∧ _ = true := h
      have hsub : boxed (sequentClosure s ∪ grzGuards (sequentClosure s)) ⊆
          boxed (sequentClosure s) ∪
            (boxed (sequentClosure s)).image fun a => .imp a (.box a) := by
        intro b hb
        simpa [mem_boxed, grzGuards, eq_comm] using hb
      refine ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans ?_
      have := Finset.card_image_le (s := boxed (sequentClosure s))
        (f := fun a => Form.imp a (.box a))
      unfold boxCount; omega
    · have : (boxed (m.leftClosure s)).card = boxCount s := by
        obtain ⟨_ | _, _ | _ | _⟩ := m <;> first | rfl | exact (h ⟨rfl, rfl⟩).elim
      omega
  refine Nat.add_le_add_left (Nat.mul_le_mul_right _ ?_) _
  calc 2 ^ (boxed (m.leftClosure s)).card ≤ 2 ^ (2 * boxCount s) :=
        Nat.pow_le_pow_right (by norm_num) hcard
    _ = 4 ^ boxCount s := by rw [pow_mul]; norm_num

/-! ## Termination -/

/-- Useful steps terminate from every sequent, in whatever order they are made. -/
-- HOL: no direct counterpart; termination of the search with a loop check.
theorem Mode.useful_wellFounded (m : Mode) :
    WellFounded fun p L : Sequent => ∃ ps, m.Useful L ps ∧ p ∈ ps := by
  refine ⟨fun s => ?_⟩
  obtain ⟨hPN, hs⟩ := m.polar s
  revert hs
  generalize sequentClosure s = N at hPN ⊢
  generalize m.leftClosure s = P at hPN ⊢
  induction s using (InvImage.wf (m.rank P N) wellFounded_lt).induction with
  | _ L ih =>
      exact fun hL => ⟨_, fun p ⟨ps, h, hp⟩ => ih p (h.rank_lt hPN hp hL) (h.within hPN hp hL)⟩

/-! ## Normal form -/

/-- The edges of the sequent lead to larger labels or, if the frames of the logic are
reflexive, to the same label. This holds for sequents without edges, and the search
preserves it. -/
-- HOL: no direct counterpart; labels in order of creation.
def Mode.Ordered (m : Mode) (L : Sequent) : Prop :=
  ∀ e ∈ L.relations, e.source ≤ e.target ∧ (m.refl = false → e.source < e.target)

/-- Useful steps preserve the order of the labels. -/
-- HOL: no direct counterpart; invariance of `Mode.Ordered` along the search.
theorem Mode.Useful.ordered {m : Mode} {L p ps} (h : m.Useful L ps) (hp : p ∈ ps)
    (hL : m.Ordered L) : m.Ordered p := by
  intro e he
  cases h with
  | decompose x φ c hd =>
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hp
      exact hL e (by rwa [put_relations, ← putAll_relations x l c])
  | close => simp at hp
  | record L e' h _ =>
      obtain rfl := List.mem_singleton.mp hp
      rcases Multiset.mem_cons.mp he with rfl | he
      · rcases h with ⟨hr, h, _⟩ | ⟨_, y, h1, h2⟩
        · exact ⟨h.le, fun h => by simp [hr] at h⟩
        · exact ⟨(hL _ h1).1.trans (hL _ h2).1,
            fun hr => ((hL _ h1).2 hr).trans ((hL _ h2).2 hr)⟩
      · exact hL e he
  | transmit L x y b _ _ _ =>
      obtain rfl := List.mem_singleton.mp hp
      exact hL e he
  | witness r g d x y a hy _ =>
      obtain rfl := List.mem_singleton.mp hp
      rcases Multiset.mem_cons.mp he with rfl | he
      · have : x < y := hy ▸ lt_fresh (marked_labels (φ := (false, .box a))
          (Multiset.mem_cons_self _ _))
        exact ⟨this.le, fun _ => this⟩
      · exact hL e he

/-- Every sequent has a finite open derivation all of whose open leaves are refuted
by their candidates, with a bound on the number of labels. If the edges of the
sequent lead to larger labels, so do those of the leaves. -/
-- HOL: no direct counterpart; finite open derivation whose open leaves are countermodels.
theorem Mode.HasRules.normal_form {m : Mode} {C : Calculus} (hC : m.HasRules C) (s : Sequent) :
    Cover (back C)
      {L | m.SelfRefuting L ∧ (m.Ordered s → m.Ordered L) ∧ L.fresh ≤ m.bound s} s := by
  classical
  obtain ⟨hPN, hW⟩ := m.polar s
  have hle : s.fresh + (m.unserved (m.leftClosure s) (sequentClosure s) s).card ≤ m.bound s := by
    refine Nat.add_le_add_left ((Finset.card_filter_le _ _).trans ?_) _
    rw [Finset.card_product, Finset.card_powerset]; rfl
  -- The conditions on the leaves refer to the initial sequent, which stays fixed.
  suffices ∀ O : Prop, (O → m.Ordered s) → Cover (back C)
      {L | m.SelfRefuting L ∧ (O → m.Ordered L) ∧ L.fresh ≤ m.bound s} s from this _ id
  intro O
  revert hle hW
  generalize m.bound s = B
  generalize sequentClosure s = N at hPN ⊢
  generalize m.leftClosure s = P at hPN ⊢
  induction s using m.useful_wellFounded.induction with
  | _ L ih =>
      intro hW hle hs
      by_cases h : m.SelfRefuting L
      · exact .hole ⟨h, hs, le_trans (Nat.le_add_right _ _) hle⟩
      · obtain ⟨ps, hstep⟩ := Mode.exists_useful h
        exact .step (hstep.back hC) fun p hp => ih p ⟨ps, hstep, hp⟩
          (hstep.within hPN hp hW) ((hstep.fresh_le hPN hp hW).trans hle)
          fun hO => hstep.ordered hp (hs hO)

end HOLMS.OpenDerivations
