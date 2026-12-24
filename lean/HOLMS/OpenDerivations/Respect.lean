import HOLMS.LabelledB

/-!
# Structures that respect a rule

A *signed structure* has worlds, a relation, and two predicates telling which
formulas are marked true and which are marked false at each world. Marks need
be neither coherent nor total, so the notion covers three kinds of objects:

* a Kripke model, where every formula has exactly one mark (`Signed.ofModel`);
* a single sequent, whose worlds are its labels (`ofSequent` in `Readings`);
* the limit of an infinite branch (`limit` in `Branch`).

A structure *respects* a rule when every realization of the conclusion extends
to a realization of some premise. For Kripke models this is soundness; for the
other two it is saturation. The bridge between the two is `Signed.Hintikka`:
Kripke models satisfy its clauses (`hintikka_ofModel`), the clauses imply
respect for the rules of K (`Hintikka.respects_K`), and a structure satisfying
them refutes in its own Kripke model everything it realizes
(`Hintikka.realizes_model`).

This module is a Lean-specific development with no direct counterpart in HOL
Light.
-/

namespace HOLMS.OpenDerivations
open HOLMS.Labelled

variable {W : Type*}

/-- Worlds, a relation, and the formulas marked true and marked false at each
world. Nothing requires the marks to be coherent or total. -/
-- HOL: no direct counterpart; common notion for Kripke models, sequents, and limits of branches.
structure Signed (W : Type*) where
  /-- Designated worlds. -/
  -- HOL: no direct counterpart; carrier of a signed structure.
  worlds : Set W
  /-- Accessibility. -/
  -- HOL: no direct counterpart; relation of a signed structure.
  rel : W → W → Prop
  /-- `pos A w`: the formula `A` is marked true at `w`. -/
  -- HOL: no direct counterpart; positive marks of a signed structure.
  pos : Form → W → Prop
  /-- `neg A w`: the formula `A` is marked false at `w`. -/
  -- HOL: no direct counterpart; negative marks of a signed structure.
  neg : Form → W → Prop

namespace Signed

/-- The assignment `ρ` maps the sequent `s`, read as a partial model, into `X`. -/
-- HOL: no direct counterpart; extends `Sequent.Counterexample` to signed structures.
structure Realizes (X : Signed W) (ρ : Label → W) (s : Sequent) : Prop where
  /-- Labels denote designated worlds. -/
  -- HOL: no direct counterpart; world clause of a realization.
  worlds : ∀ x, ρ x ∈ X.worlds
  /-- Relational atoms are edges of `X`. -/
  -- HOL: no direct counterpart; relational clause of a realization.
  rel : ∀ a ∈ s.relations, X.rel (ρ a.source) (ρ a.target)
  /-- Formulas on the left are marked true. -/
  -- HOL: no direct counterpart; antecedent clause of a realization.
  left : ∀ φ ∈ s.left, X.pos φ.formula (ρ φ.label)
  /-- Formulas on the right are marked false. -/
  -- HOL: no direct counterpart; succedent clause of a realization.
  right : ∀ φ ∈ s.right, X.neg φ.formula (ρ φ.label)

/-- `X` respects the step `ps / s`: every realization of the conclusion extends
to a realization of some premise. -/
-- HOL: no direct counterpart; common form of soundness and saturation, for one step.
def RespectsStep (X : Signed W) (ps : List Sequent) (s : Sequent) : Prop :=
  ∀ ρ, X.Realizes ρ s →
    ∃ p ∈ ps, ∃ ρ', (∀ l ∈ s.labels, ρ' l = ρ l) ∧ X.Realizes ρ' p

/-- `X` respects every step of a calculus. -/
-- HOL: no direct counterpart; common form of soundness and saturation, for a calculus.
def Respects (X : Signed W) (C : Calculus) : Prop :=
  ∀ name args ps s, C name args ps s → X.RespectsStep ps s

/-- Respecting a calculus passes to any calculus it includes. -/
-- HOL: no direct counterpart; transfer of respect along inclusions of calculi.
theorem Respects.mono {X : Signed W} {C D : Calculus} (h : X.Respects D)
    (hCD : C.Included D) : X.Respects C := fun n a ps s hs => h n a ps s (hCD _ _ _ _ hs)

/-- Respect can be checked one rule family at a time. -/
-- HOL: no direct counterpart; compositional respect for unions of calculi.
theorem respects_union {X : Signed W} {C D : Calculus} :
    X.Respects (C.union D) ↔ X.Respects C ∧ X.Respects D :=
  ⟨fun h => ⟨fun n a ps s hs => h n a ps s (.inl hs), fun n a ps s hs => h n a ps s (.inr hs)⟩,
   fun h n a ps s hs => hs.elim (h.1 n a ps s) (h.2 n a ps s)⟩

/-- `respects_union` for a list of rule families. -/
-- HOL: no direct counterpart; compositional respect for finite unions of calculi.
theorem respects_unions {X : Signed W} {l : List Calculus} :
    X.Respects (Calculus.unions l) ↔ ∀ C ∈ l, X.Respects C := by
  induction l with
  | nil => simp [Calculus.unions, Calculus.empty, Respects]
  | cons C l ih => simp [Calculus.unions, respects_union, ih]

/-- Respect for a single named rule schema. -/
-- HOL: no direct counterpart; respect for a calculus with one named rule.
theorem respects_singleton {X : Signed W} {n : String} {σ : RuleSchema} :
    X.Respects (Calculus.singleton n σ) ↔ ∀ args ps s, σ args ps s → X.RespectsStep ps s :=
  ⟨fun h args ps s hs => h n args ps s ⟨rfl, hs⟩, fun h _ args ps s hs => h args ps s hs.2⟩

/-! ## Realizations -/

/-- A realization only depends on the labels occurring in the sequent. -/
-- HOL: no direct counterpart; helper for `Realizes.update`.
theorem Realizes.congr {X : Signed W} {ρ ρ' : Label → W} {s : Sequent}
    (h : X.Realizes ρ s) (hw : ∀ x, ρ' x ∈ X.worlds)
    (hρ : ∀ l ∈ s.labels, ρ' l = ρ l) : X.Realizes ρ' s := by
  have hrel : ∀ a ∈ s.relations, a.source ∈ s.labels ∧ a.target ∈ s.labels := by
    intro a ha
    constructor <;> simp only [Sequent.labels, Finset.mem_union, Finset.mem_biUnion,
      Multiset.mem_toFinset] <;> exact .inl (.inl ⟨a, ha, by simp⟩)
  have hl : ∀ φ ∈ s.left, φ.label ∈ s.labels := by
    intro φ hφ
    simp only [Sequent.labels, Finset.mem_union, Finset.mem_image, Multiset.mem_toFinset]
    exact .inl (.inr ⟨φ, hφ, rfl⟩)
  have hr : ∀ φ ∈ s.right, φ.label ∈ s.labels := by
    intro φ hφ
    simp only [Sequent.labels, Finset.mem_union, Finset.mem_image, Multiset.mem_toFinset]
    exact .inr ⟨φ, hφ, rfl⟩
  refine ⟨hw, fun a ha => ?_, fun φ hφ => ?_, fun φ hφ => ?_⟩
  · rw [hρ _ (hrel a ha).1, hρ _ (hrel a ha).2]; exact h.rel a ha
  · rw [hρ _ (hl φ hφ)]; exact h.left φ hφ
  · rw [hρ _ (hr φ hφ)]; exact h.right φ hφ

/-- A fresh label can be sent to any world without spoiling a realization. -/
-- HOL: no direct counterpart; eigenlabel argument for the rules that introduce a label.
theorem Realizes.update {X : Signed W} {ρ : Label → W} {s : Sequent} (h : X.Realizes ρ s)
    {y : Label} (fresh : y ∉ s.labels) {v : W} (hv : v ∈ X.worlds) :
    (∀ l ∈ s.labels, Function.update ρ y v l = ρ l) ∧
      X.Realizes (Function.update ρ y v) s := by
  have hupd : ∀ l ∈ s.labels, Function.update ρ y v l = ρ l := fun l hl => by
    have : l ≠ y := fun hly => fresh (hly ▸ hl)
    simp [this]
  refine ⟨hupd, h.congr (fun z => ?_) hupd⟩
  by_cases hz : z = y
  · subst hz; simpa using hv
  · simpa [hz] using h.worlds z

/-! ## Kripke models as signed structures -/

/-- A Kripke model marks every formula according to its truth value. -/
-- HOL: no direct counterpart; embedding of Kripke models into signed structures.
def ofModel (F : Frame W) (V : Valuation W) : Signed W :=
  ⟨F.worlds, F.rel, fun A w => Form.holds F V A w, fun A w => ¬Form.holds F V A w⟩

/-- Realizing a sequent in a Kripke model is the same as refuting it there. -/
-- HOL: no direct counterpart; relates realizations to `Sequent.Counterexample`.
theorem realizes_ofModel {F : Frame W} {V : Valuation W} {ρ : Label → W} {s : Sequent} :
    (ofModel F V).Realizes ρ s ↔
      LabelAssignment.Respects F ρ ∧ s.Counterexample F V ρ :=
  ⟨fun h => ⟨h.worlds, h.rel, h.left, h.right⟩,
   fun h => ⟨h.1, h.2.relations, h.2.left, h.2.right⟩⟩

/-- The frame underlying a signed structure. -/
-- HOL: no direct counterpart; Kripke frame read off a signed structure.
def frame (X : Signed W) : Frame W := ⟨X.worlds, X.rel⟩

/-- The valuation of a signed structure: an atom holds where it is marked true.
All other marks are forgotten. -/
-- HOL: no direct counterpart; valuation read off a signed structure.
def val (X : Signed W) : Valuation W := fun a w => X.pos (.atom a) w

/-! ## Hintikka clauses -/

/-- The clauses that the propositional rules impose at each single world. They
say nothing about the relation. -/
-- HOL: no direct counterpart; propositional part of the Hintikka clauses.
structure Local (X : Signed W) : Prop where
  /-- No atom carries both marks. -/
  -- HOL: no direct counterpart; clause for atoms.
  atom : ∀ w ∈ X.worlds, ∀ a, X.pos (.atom a) w → X.neg (.atom a) w → False
  /-- Falsity is not marked true. -/
  -- HOL: no direct counterpart; clause for falsity on the left.
  falsum : ∀ w ∈ X.worlds, ¬X.pos .falsum w
  /-- Truth is not marked false. -/
  -- HOL: no direct counterpart; clause for truth on the right.
  verum : ∀ w ∈ X.worlds, ¬X.neg .verum w
  /-- Left rule for negation. -/
  -- HOL: no direct counterpart; clause for negation on the left.
  neg_pos : ∀ w ∈ X.worlds, ∀ a, X.pos (.neg a) w → X.neg a w
  /-- Right rule for negation. -/
  -- HOL: no direct counterpart; clause for negation on the right.
  neg_neg : ∀ w ∈ X.worlds, ∀ a, X.neg (.neg a) w → X.pos a w
  /-- Left rule for conjunction. -/
  -- HOL: no direct counterpart; clause for conjunction on the left.
  conj_pos : ∀ w ∈ X.worlds, ∀ a b, X.pos (.conj a b) w → X.pos a w ∧ X.pos b w
  /-- Right rule for conjunction. -/
  -- HOL: no direct counterpart; clause for conjunction on the right.
  conj_neg : ∀ w ∈ X.worlds, ∀ a b, X.neg (.conj a b) w → X.neg a w ∨ X.neg b w
  /-- Left rule for disjunction. -/
  -- HOL: no direct counterpart; clause for disjunction on the left.
  disj_pos : ∀ w ∈ X.worlds, ∀ a b, X.pos (.disj a b) w → X.pos a w ∨ X.pos b w
  /-- Right rule for disjunction. -/
  -- HOL: no direct counterpart; clause for disjunction on the right.
  disj_neg : ∀ w ∈ X.worlds, ∀ a b, X.neg (.disj a b) w → X.neg a w ∧ X.neg b w
  /-- Left rule for implication. -/
  -- HOL: no direct counterpart; clause for implication on the left.
  imp_pos : ∀ w ∈ X.worlds, ∀ a b, X.pos (.imp a b) w → X.neg a w ∨ X.pos b w
  /-- Right rule for implication. -/
  -- HOL: no direct counterpart; clause for implication on the right.
  imp_neg : ∀ w ∈ X.worlds, ∀ a b, X.neg (.imp a b) w → X.pos a w ∧ X.neg b w
  /-- Left rule for the biconditional. -/
  -- HOL: no direct counterpart; clause for the biconditional on the left.
  iff_pos : ∀ w ∈ X.worlds, ∀ a b, X.pos (.iff a b) w →
    X.pos (.imp a b) w ∧ X.pos (.imp b a) w
  /-- Right rule for the biconditional. -/
  -- HOL: no direct counterpart; clause for the biconditional on the right.
  iff_neg : ∀ w ∈ X.worlds, ∀ a b, X.neg (.iff a b) w →
    (X.pos a w ∧ X.neg b w) ∨ (X.pos b w ∧ X.neg a w)

/-- The local clauses together with the two clauses for box, the only ones that
mention the relation. -/
-- HOL: no direct counterpart; saturation clauses satisfied by Kripke models and by limits.
structure Hintikka (X : Signed W) : Prop extends X.Local where
  /-- A true box is transmitted along every edge. -/
  -- HOL: no direct counterpart; clause for box on the left.
  box_pos : ∀ w ∈ X.worlds, ∀ a, X.pos (.box a) w →
    ∀ v ∈ X.worlds, X.rel w v → X.pos a v
  /-- A false box has a witness. -/
  -- HOL: no direct counterpart; clause for box on the right.
  box_neg : ∀ w ∈ X.worlds, ∀ a, X.neg (.box a) w →
    ∃ v ∈ X.worlds, X.rel w v ∧ X.neg a v

/-- Kripke models satisfy the Hintikka clauses. -/
-- HOL: no direct counterpart; bridge from Kripke models to the Hintikka clauses.
theorem hintikka_ofModel (F : Frame W) (V : Valuation W) : (ofModel F V).Hintikka := by
  refine ⟨by constructor <;> intros <;> simp_all [ofModel, Form.holds] <;> tauto, ?_, ?_⟩ <;>
    intros <;> simp_all [ofModel, Form.holds]

/-- Truth lemma: marks agree with truth in the Kripke model that keeps only the
atoms. -/
-- HOL: no direct counterpart; plays the role of `GEN_TRUTH_LEMMA` (`gen_completeness.ml`).
theorem Hintikka.truth {X : Signed W} (h : X.Hintikka) (A : Form) :
    ∀ w ∈ X.worlds, (X.pos A w → Form.holds X.frame X.val A w) ∧
      (X.neg A w → ¬Form.holds X.frame X.val A w) := by
  induction A with
  | falsum => exact fun w hw => ⟨fun hp => (h.falsum w hw hp).elim, fun _ hf => hf⟩
  | verum => exact fun w hw => ⟨fun _ => trivial, fun hn => (h.verum w hw hn).elim⟩
  | atom a => exact fun w hw => ⟨id, fun hn hp => h.atom w hw a hp hn⟩
  | neg a ih =>
      intro w hw
      have := ih w hw; have h1 := h.neg_pos w hw a; have h2 := h.neg_neg w hw a
      simp only [Form.holds]; tauto
  | conj a b iha ihb =>
      intro w hw
      have := iha w hw; have := ihb w hw
      have h1 := h.conj_pos w hw a b; have h2 := h.conj_neg w hw a b
      simp only [Form.holds]; tauto
  | disj a b iha ihb =>
      intro w hw
      have := iha w hw; have := ihb w hw
      have h1 := h.disj_pos w hw a b; have h2 := h.disj_neg w hw a b
      simp only [Form.holds]; tauto
  | imp a b iha ihb =>
      intro w hw
      have := iha w hw; have := ihb w hw
      have h1 := h.imp_pos w hw a b; have h2 := h.imp_neg w hw a b
      simp only [Form.holds]; tauto
  | iff a b iha ihb =>
      intro w hw
      have := iha w hw; have := ihb w hw
      have h1 := h.iff_pos w hw a b; have h2 := h.iff_neg w hw a b
      have h3 := h.imp_pos w hw a b; have h4 := h.imp_pos w hw b a
      simp only [Form.holds]; tauto
  | box a ih =>
      intro w hw
      refine ⟨fun hp v hv hwv => (ih v hv).1 (h.box_pos w hw a hp v hv hwv), fun hn hb => ?_⟩
      obtain ⟨v, hv, hwv, hav⟩ := h.box_neg w hw a hn
      exact (ih v hv).2 hav (hb v hv hwv)

/-- What a Hintikka structure realizes is refuted by its Kripke model, with the
same assignment. -/
-- HOL: no direct counterpart; countermodel obtained from a Hintikka structure.
theorem Hintikka.realizes_model {X : Signed W} (h : X.Hintikka) {ρ s}
    (hs : X.Realizes ρ s) : (ofModel X.frame X.val).Realizes ρ s :=
  ⟨hs.worlds, hs.rel, fun φ hφ => (h.truth _ _ (hs.worlds _)).1 (hs.left φ hφ),
    fun φ hφ => (h.truth _ _ (hs.worlds _)).2 (hs.right φ hφ)⟩

/-- No formula, atomic or not, carries both marks in a Hintikka structure. -/
-- HOL: no direct counterpart; coherence of the marks, by the truth lemma.
theorem Hintikka.consistent {X : Signed W} (h : X.Hintikka) {A w} (hw : w ∈ X.worlds)
    (h1 : X.pos A w) (h2 : X.neg A w) : False :=
  (h.truth A w hw).2 h2 ((h.truth A w hw).1 h1)

/-! ## Respecting the rules of the repository -/

/-- A Hintikka structure respects all the rules of K. -/
-- HOL: no direct counterpart; saturation, stated as respect for the rules of K.
theorem Hintikka.respects_K {X : Signed W} (h : X.Hintikka) : X.Respects K := by
  -- Steps that leave the assignment unchanged.
  have keep : ∀ {ps : List Sequent} {s : Sequent},
      (∀ ρ, X.Realizes ρ s → ∃ p ∈ ps, X.Realizes ρ p) → X.RespectsStep ps s :=
    fun H ρ hρ => let ⟨p, hp, hr⟩ := H ρ hρ; ⟨p, hp, ρ, fun _ _ => rfl, hr⟩
  simp only [K, standardCalculus, propositionalCalculus, respects_unions, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, respects_singleton]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro _ _ _ ⟨r, g, d, x, a⟩ ρ ⟨hw, hr, hl, hd⟩
    exact (h.consistent (hw x) (hl ⟨x, a⟩ (by simp)) (hd ⟨x, a⟩ (by simp))).elim
  · rintro _ _ _ ⟨r, g, d, x⟩ ρ ⟨hw, hr, hl, hd⟩
    exact (h.falsum _ (hw x) (hl ⟨x, .falsum⟩ (by simp))).elim
  · rintro _ _ _ ⟨r, g, d, x⟩ ρ ⟨hw, hr, hl, hd⟩
    exact (h.verum _ (hw x) (hd ⟨x, .verum⟩ (by simp))).elim
  · rintro _ _ _ ⟨r, g, d, x⟩
    exact keep fun ρ ⟨hw, hr, hl, hd⟩ => ⟨_, .head _, hw, hr, fun φ hφ => hl φ (by simp [hφ]), hd⟩
  · rintro _ _ _ ⟨r, g, d, x⟩
    exact keep fun ρ ⟨hw, hr, hl, hd⟩ => ⟨_, .head _, hw, hr, hl, fun φ hφ => hd φ (by simp [hφ])⟩
  · rintro _ _ _ ⟨r, g, d, x, a⟩
    refine keep fun ρ ⟨hw, hr, hl, hd⟩ => ?_
    simp only [Multiset.mem_cons, forall_eq_or_imp] at hl
    have := h.neg_pos _ (hw x) a hl.1
    exact ⟨_, .head _, hw, hr, hl.2, by simpa [this] using hd⟩
  · rintro _ _ _ ⟨r, g, d, x, a⟩
    refine keep fun ρ ⟨hw, hr, hl, hd⟩ => ?_
    simp only [Multiset.mem_cons, forall_eq_or_imp] at hd
    have := h.neg_neg _ (hw x) a hd.1
    exact ⟨_, .head _, hw, hr, by simpa [this] using hl, hd.2⟩
  · rintro _ _ _ ⟨r, g, d, x, a, b⟩
    refine keep fun ρ ⟨hw, hr, hl, hd⟩ => ?_
    simp only [Multiset.mem_cons, forall_eq_or_imp] at hl
    have := h.conj_pos _ (hw x) a b hl.1
    exact ⟨_, .head _, hw, hr, by simpa [this] using hl.2, hd⟩
  · rintro _ _ _ ⟨r, g, d, x, a, b⟩
    refine keep fun ρ ⟨hw, hr, hl, hd⟩ => ?_
    simp only [Multiset.mem_cons, forall_eq_or_imp] at hd
    rcases h.conj_neg _ (hw x) a b hd.1 with h1 | h1
    · exact ⟨_, .head _, hw, hr, hl, by simpa [h1] using hd.2⟩
    · exact ⟨_, .tail _ (.head _), hw, hr, hl, by simpa [h1] using hd.2⟩
  · rintro _ _ _ ⟨r, g, d, x, a, b⟩
    refine keep fun ρ ⟨hw, hr, hl, hd⟩ => ?_
    simp only [Multiset.mem_cons, forall_eq_or_imp] at hl
    rcases h.disj_pos _ (hw x) a b hl.1 with h1 | h1
    · exact ⟨_, .head _, hw, hr, by simpa [h1] using hl.2, hd⟩
    · exact ⟨_, .tail _ (.head _), hw, hr, by simpa [h1] using hl.2, hd⟩
  · rintro _ _ _ ⟨r, g, d, x, a, b⟩
    refine keep fun ρ ⟨hw, hr, hl, hd⟩ => ?_
    simp only [Multiset.mem_cons, forall_eq_or_imp] at hd
    have := h.disj_neg _ (hw x) a b hd.1
    exact ⟨_, .head _, hw, hr, hl, by simpa [this] using hd.2⟩
  · rintro _ _ _ ⟨r, g, d, x, a, b⟩
    refine keep fun ρ ⟨hw, hr, hl, hd⟩ => ?_
    simp only [Multiset.mem_cons, forall_eq_or_imp] at hl
    rcases h.imp_pos _ (hw x) a b hl.1 with h1 | h1
    · exact ⟨_, .head _, hw, hr, hl.2, by simpa [h1] using hd⟩
    · exact ⟨_, .tail _ (.head _), hw, hr, by simpa [h1] using hl.2, hd⟩
  · rintro _ _ _ ⟨r, g, d, x, a, b⟩
    refine keep fun ρ ⟨hw, hr, hl, hd⟩ => ?_
    simp only [Multiset.mem_cons, forall_eq_or_imp] at hd
    have := h.imp_neg _ (hw x) a b hd.1
    exact ⟨_, .head _, hw, hr, by simpa [this] using hl, by simpa [this] using hd.2⟩
  · rintro _ _ _ ⟨r, g, d, x, a, b⟩
    refine keep fun ρ ⟨hw, hr, hl, hd⟩ => ?_
    simp only [Multiset.mem_cons, forall_eq_or_imp] at hl
    have := h.iff_pos _ (hw x) a b hl.1
    exact ⟨_, .head _, hw, hr, by simpa [this] using hl.2, hd⟩
  · rintro _ _ _ ⟨r, g, d, x, a, b⟩
    refine keep fun ρ ⟨hw, hr, hl, hd⟩ => ?_
    simp only [Multiset.mem_cons, forall_eq_or_imp] at hd
    rcases h.iff_neg _ (hw x) a b hd.1 with h1 | h1
    · exact ⟨_, .head _, hw, hr, by simpa [h1] using hl, by simpa [h1] using hd.2⟩
    · exact ⟨_, .tail _ (.head _), hw, hr, by simpa [h1] using hl, by simpa [h1] using hd.2⟩
  · rintro _ _ _ ⟨r, g, d, x, y, a⟩
    refine keep fun ρ ⟨hw, hr, hl, hd⟩ => ?_
    have := h.box_pos _ (hw x) a (hl ⟨x, .box a⟩ (by simp)) _ (hw y) (hr ⟨x, y⟩ (by simp))
    refine ⟨_, .head _, hw, hr, ?_, hd⟩
    intro φ hφ
    rcases Multiset.mem_cons.mp hφ with rfl | hφ
    · exact this
    · exact hl φ hφ
  · -- Box-right: the fresh label is sent to a witness of the false box.
    rintro _ _ _ ⟨r, g, d, x, y, a, fresh⟩ ρ hρ
    obtain ⟨v, hv, hxv, hav⟩ := h.box_neg _ (hρ.worlds x) a (hρ.right ⟨x, .box a⟩ (by simp))
    obtain ⟨hupd, hw', hr', hl', hd'⟩ := hρ.update fresh hv
    have hx : Function.update ρ y v x = ρ x := hupd x (by simp [Sequent.labels])
    refine ⟨_, List.mem_singleton.mpr rfl, Function.update ρ y v, hupd, hw', ?_, hl', ?_⟩
    · intro e he
      rcases Multiset.mem_cons.mp he with rfl | he
      · simpa [hx] using hxv
      · exact hr' e he
    · intro φ hφ
      rcases Multiset.mem_cons.mp hφ with rfl | hφ
      · simpa using hav
      · exact hd' φ (by simp [hφ])

/-- Soundness of K in the present terms: every Kripke model respects its rules. -/
-- HOL: no direct counterpart; collects the facts that `HOLDS_NNFC_UNFOLD`, `HOLDS_LEFT_BOX`,
-- and `HOLDS_RIGHT_BOX` (`gen_decid.ml`) give to the shallow tactics.
theorem ofModel_respects_K (F : Frame W) (V : Valuation W) : (ofModel F V).Respects K :=
  (hintikka_ofModel F V).respects_K

/-- A reflexive structure respects the reflexivity rule. -/
-- HOL: no direct counterpart; soundness of the reflexivity rule, for signed structures.
theorem respects_refl {X : Signed W} (h : REFLEXIVE X.worlds X.rel) :
    X.Respects reflCalculus := by
  rw [respects_singleton]
  rintro _ _ _ ⟨r, g, d, x⟩ ρ ⟨hw, hr, hl, hd⟩
  refine ⟨_, .head _, ρ, fun _ _ => rfl, hw, ?_, hl, hd⟩
  intro e he
  rcases Multiset.mem_cons.mp he with rfl | he
  · exact h _ (hw _)
  · exact hr e he

/-- A symmetric structure respects the symmetry rule. -/
-- HOL: no direct counterpart; soundness of the symmetry rule, for signed structures.
theorem respects_symm {X : Signed W} (h : SYMMETRIC X.worlds X.rel) :
    X.Respects symmCalculus := by
  rw [respects_singleton]
  rintro _ _ _ ⟨r, g, d, x, y⟩ ρ ⟨hw, hr, hl, hd⟩
  refine ⟨_, .head _, ρ, fun _ _ => rfl, hw, ?_, hl, hd⟩
  intro e he
  rcases Multiset.mem_cons.mp he with rfl | he
  · exact h _ _ (hw _) (hw _) (hr ⟨x, y⟩ (by simp))
  · exact hr e he

end Signed

end HOLMS.OpenDerivations
