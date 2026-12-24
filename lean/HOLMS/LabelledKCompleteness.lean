import HOLMS.LabelledK

/-!
# Hintikka branches for labelled K

This module contains the semantic core of a completeness proof for the deep
labelled calculus `HOLMS.Labelled.K`.  A `KHintikka` branch is a set-based,
multiplicity-free record of relational and signed formula constraints, closed
under the backwards rules of the calculus.  Its canonical Kripke model has
the labels themselves as worlds.

The construction in this file deliberately stops before the proof-search
part of completeness.  The remaining theorem is the saturation/extension
lemma saying that every non-derivable finite labelled sequent is contained in
a `KHintikka` branch.  Once that lemma is available, `counterexample_of_contains`
below turns it immediately into a Kripke countermodel.
-/

namespace HOLMS.Labelled

/-- A saturated open branch for the labelled K rules.

The propositional clauses follow the backwards proof rules.  In particular,
the clauses corresponding to binary rules record the premise selected on an
open branch.  The box clauses say that boxed assumptions propagate along all
recorded edges and that every refuted box has a recorded counterexample
successor. -/
structure KHintikka where
  /-- Accessibility atoms accumulated on the branch. -/
  relations : Set RelAtom
  /-- Formula constraints required to be true. -/
  left : Set LFormula
  /-- Formula constraints required to be false. -/
  right : Set LFormula
  /-- Atomic constraints do not occur with both signs. -/
  atom_consistent :
    ∀ x a, ⟨x, .atom a⟩ ∈ left → ⟨x, .atom a⟩ ∈ right → False
  /-- Falsity cannot occur on the true side of an open branch. -/
  falsum_not_left : ∀ x, ⟨x, .falsum⟩ ∉ left
  /-- Truth cannot occur on the false side of an open branch. -/
  verum_not_right : ∀ x, ⟨x, .verum⟩ ∉ right
  /-- Backwards closure for negation on the left. -/
  neg_left : ∀ x a, ⟨x, .neg a⟩ ∈ left → ⟨x, a⟩ ∈ right
  /-- Backwards closure for negation on the right. -/
  neg_right : ∀ x a, ⟨x, .neg a⟩ ∈ right → ⟨x, a⟩ ∈ left
  /-- Backwards closure for conjunction on the left. -/
  conj_left : ∀ x a b, ⟨x, .conj a b⟩ ∈ left →
    ⟨x, a⟩ ∈ left ∧ ⟨x, b⟩ ∈ left
  /-- An open branch selects a refuted conjunct on the right. -/
  conj_right : ∀ x a b, ⟨x, .conj a b⟩ ∈ right →
    ⟨x, a⟩ ∈ right ∨ ⟨x, b⟩ ∈ right
  /-- An open branch selects a true disjunct on the left. -/
  disj_left : ∀ x a b, ⟨x, .disj a b⟩ ∈ left →
    ⟨x, a⟩ ∈ left ∨ ⟨x, b⟩ ∈ left
  /-- Backwards closure for disjunction on the right. -/
  disj_right : ∀ x a b, ⟨x, .disj a b⟩ ∈ right →
    ⟨x, a⟩ ∈ right ∧ ⟨x, b⟩ ∈ right
  /-- An open branch makes a true implication vacuous or its consequent true. -/
  imp_left : ∀ x a b, ⟨x, .imp a b⟩ ∈ left →
    ⟨x, a⟩ ∈ right ∨ ⟨x, b⟩ ∈ left
  /-- A refuted implication has a true antecedent and false consequent. -/
  imp_right : ∀ x a b, ⟨x, .imp a b⟩ ∈ right →
    ⟨x, a⟩ ∈ left ∧ ⟨x, b⟩ ∈ right
  /-- The left biconditional rule exposes its two implications. -/
  iff_left : ∀ x a b, ⟨x, .iff a b⟩ ∈ left →
    ⟨x, .imp a b⟩ ∈ left ∧ ⟨x, .imp b a⟩ ∈ left
  /-- An open branch refuting a biconditional selects one direction of failure. -/
  iff_right : ∀ x a b, ⟨x, .iff a b⟩ ∈ right →
    (⟨x, a⟩ ∈ left ∧ ⟨x, b⟩ ∈ right) ∨
      (⟨x, b⟩ ∈ left ∧ ⟨x, a⟩ ∈ right)
  /-- A true box propagates its body along every branch edge. -/
  box_left : ∀ x y a, ⟨x, .box a⟩ ∈ left → ⟨x, y⟩ ∈ relations →
    ⟨y, a⟩ ∈ left
  /-- Every false box has a recorded successor falsifying its body. -/
  box_right : ∀ x a, ⟨x, .box a⟩ ∈ right →
    ∃ y, ⟨x, y⟩ ∈ relations ∧ ⟨y, a⟩ ∈ right

namespace KHintikka

/-- The canonical frame of a Hintikka branch.  All natural-number labels are
designated worlds; only the recorded relational atoms are accessible edges. -/
def canonicalFrame (branch : KHintikka) : Frame Label where
  worlds := Set.univ
  rel := fun x y => ⟨x, y⟩ ∈ branch.relations

/-- Atoms are true exactly where the branch puts them on the left. -/
def canonicalValuation (branch : KHintikka) : Valuation Label :=
  fun a x => ⟨x, .atom a⟩ ∈ branch.left

/-- Labels denote themselves in the canonical model. -/
def canonicalAssignment : LabelAssignment Label := id

/-- The identity assignment designates a world for every label. -/
theorem canonicalAssignment_respects (branch : KHintikka) :
    canonicalAssignment.Respects branch.canonicalFrame := by
  intro x
  simp [canonicalFrame]

/-- Simultaneous truth lemma for the canonical model of a Hintikka branch. -/
theorem truth_lemma (branch : KHintikka) (p : Form) :
    (∀ x, ⟨x, p⟩ ∈ branch.left →
      Form.holds branch.canonicalFrame branch.canonicalValuation p x) ∧
    (∀ x, ⟨x, p⟩ ∈ branch.right →
      ¬Form.holds branch.canonicalFrame branch.canonicalValuation p x) := by
  induction p with
  | falsum =>
      constructor
      · intro x hx
        exact (branch.falsum_not_left x hx).elim
      · intro x _
        simp [Form.holds]
  | verum =>
      constructor
      · intro x _
        simp [Form.holds]
      · intro x hx
        exact (branch.verum_not_right x hx).elim
  | atom a =>
      constructor
      · intro x hx
        simpa [Form.holds, canonicalValuation] using hx
      · intro x hx hholds
        exact branch.atom_consistent x a hholds hx
  | neg a ih =>
      constructor
      · intro x hx
        simpa only [Form.holds] using ih.2 x (branch.neg_left x a hx)
      · intro x hx hneg
        exact hneg (ih.1 x (branch.neg_right x a hx))
  | conj a b iha ihb =>
      constructor
      · intro x hx
        obtain ⟨ha, hb⟩ := branch.conj_left x a b hx
        exact ⟨iha.1 x ha, ihb.1 x hb⟩
      · intro x hx hab
        rcases branch.conj_right x a b hx with ha | hb
        · exact iha.2 x ha hab.1
        · exact ihb.2 x hb hab.2
  | disj a b iha ihb =>
      constructor
      · intro x hx
        rcases branch.disj_left x a b hx with ha | hb
        · exact Or.inl (iha.1 x ha)
        · exact Or.inr (ihb.1 x hb)
      · intro x hx hab
        obtain ⟨ha, hb⟩ := branch.disj_right x a b hx
        rcases hab with ha' | hb'
        · exact iha.2 x ha ha'
        · exact ihb.2 x hb hb'
  | imp a b iha ihb =>
      constructor
      · intro x hx ha
        rcases branch.imp_left x a b hx with hna | hb
        · exact (iha.2 x hna ha).elim
        · exact ihb.1 x hb
      · intro x hx hab
        obtain ⟨ha, hb⟩ := branch.imp_right x a b hx
        exact ihb.2 x hb (hab (iha.1 x ha))
  | iff a b iha ihb =>
      constructor
      · intro x hx
        obtain ⟨hab, hba⟩ := branch.iff_left x a b hx
        constructor
        · intro ha
          rcases branch.imp_left x a b hab with hna | hb
          · exact (iha.2 x hna ha).elim
          · exact ihb.1 x hb
        · intro hb
          rcases branch.imp_left x b a hba with hnb | ha
          · exact (ihb.2 x hnb hb).elim
          · exact iha.1 x ha
      · intro x hx hab
        rcases branch.iff_right x a b hx with h | h
        · exact ihb.2 x h.2 (hab.mp (iha.1 x h.1))
        · exact iha.2 x h.2 (hab.mpr (ihb.1 x h.1))
  | box a ih =>
      constructor
      · intro x hx y _ hxy
        exact ih.1 y (branch.box_left x y a hx hxy)
      · intro x hx hbox
        obtain ⟨y, hxy, hy⟩ := branch.box_right x a hx
        exact ih.2 y hy (hbox y (by simp [canonicalFrame]) hxy)

/-- Left membership gives truth in the canonical model. -/
theorem holds_of_mem_left (branch : KHintikka) {x : Label} {p : Form}
    (hp : ⟨x, p⟩ ∈ branch.left) :
    Form.holds branch.canonicalFrame branch.canonicalValuation p x :=
  (branch.truth_lemma p).1 x hp

/-- Right membership gives falsity in the canonical model. -/
theorem not_holds_of_mem_right (branch : KHintikka) {x : Label} {p : Form}
    (hp : ⟨x, p⟩ ∈ branch.right) :
    ¬Form.holds branch.canonicalFrame branch.canonicalValuation p x :=
  (branch.truth_lemma p).2 x hp

/-- A branch contains a finite sequent when it contains every relational and
signed formula occurrence of that sequent.  Multiplicities are intentionally
irrelevant on the semantic side. -/
structure Contains (branch : KHintikka) (s : Sequent) : Prop where
  relations : ∀ atom, atom ∈ s.relations → atom ∈ branch.relations
  left : ∀ formula, formula ∈ s.left → formula ∈ branch.left
  right : ∀ formula, formula ∈ s.right → formula ∈ branch.right

/-- A contained sequent is refuted by the branch's canonical model and the
identity assignment. -/
theorem counterexample_of_contains (branch : KHintikka) {s : Sequent}
    (hs : branch.Contains s) :
    s.Counterexample branch.canonicalFrame branch.canonicalValuation
      canonicalAssignment := by
  constructor
  · intro atom hatom
    exact hs.relations atom hatom
  · intro formula hformula
    simpa [LFormula.Holds, canonicalAssignment] using
      branch.holds_of_mem_left (hs.left formula hformula)
  · intro formula hformula
    simpa [LFormula.Holds, canonicalAssignment] using
      branch.not_holds_of_mem_right (hs.right formula hformula)

/-- A contained sequent therefore has a genuine Kripke countermodel, including
the side condition that its label assignment designates worlds of the frame. -/
theorem countermodel_of_contains (branch : KHintikka) {s : Sequent}
    (hs : branch.Contains s) :
    ∃ frame : Frame Label, ∃ valuation : Valuation Label,
      ∃ assignment : LabelAssignment Label,
        assignment.Respects frame ∧
          s.Counterexample frame valuation assignment :=
  ⟨branch.canonicalFrame, branch.canonicalValuation, canonicalAssignment,
    branch.canonicalAssignment_respects, branch.counterexample_of_contains hs⟩

end KHintikka

/-!
## Remaining saturation theorem

No extension theorem is assumed in this module.  The missing proof-search
result, to be established separately, has the following intended shape:

```
¬ Derivable K s → ∃ branch : KHintikka, branch.Contains s
```

It is the only non-semantic step needed to turn the construction above into
completeness for arbitrary labelled sequents.  Its proof must preserve
non-derivability while selecting an open premise of every backwards rule,
create fresh witnesses for `boxRight`, and process each `boxLeft` pair only
once so that saturation terminates.
-/

end HOLMS.Labelled
