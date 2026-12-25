# Open derivations: proofs and countermodels in one object

**Status.** This folder is exploratory. Every result listed with a theorem name
is proved in Lean, without `sorry` and with the standard axioms only (`propext`,
`Classical.choice`, `Quot.sound`). Everything else is marked as argued by hand,
or as an idea.

The folder is not imported by `HOLMS.lean`, because it depends on
[`LabelledKSearch.lean`](../LabelledKSearch.lean) and
[`LabelledKCompleteness.lean`](../LabelledKCompleteness.lean), which are still in
progress. To check it, run this command from `lean/`:

```
lake build HOLMS.OpenDerivations
```

## The question

A derivation proves a formula. An *open* derivation has leaves that are not
closed yet, and would like to become a proof. If it is *saturated*, that is, if
no rule has anything new to say about some open leaf, then it is a failed proof,
and in good cases it encodes a countermodel.

The aim is to give both readings to every derivation, whether it is closed,
saturated, or somewhere in between.

## The answer

For the labelled calculi of HOLMS this is possible, and the statement is short.

> Let `t` be an open derivation with root `S` and open leaves `L₁, …, Lₙ`, and let
> `M` be a Kripke model based on a frame of the logic. Then `M` refutes `S` if
> and only if `M` refutes some `Lᵢ`.

* From left to right the derivation is read as a **proof** of `S` from
  `L₁, …, Lₙ`. This is soundness, and it is the only direction that needs the
  frame class.
* From right to left it is read as a **countermodel** under construction: any
  countermodel of a leaf is a countermodel of the root, with the same assignment
  of worlds to labels. This is invertibility of the rules.

A closed derivation is the case `n = 0`. A half-finished derivation is therefore
not a defective proof. It is already a theorem: in every such model, the root is
valid exactly when all the open leaves are.

**Smallest example.** One step of the derivation of `□p → p` leads to the leaf
`0:□p ⇒ 0:p`. In K this leaf is already a countermodel: a world without
successors, where `p` is false. In T the same leaf can be closed. The derivation
is the same object in both logics; what changes is the class of models. See
[`Examples.lean`](Examples.lean).

The "good cases" are those in which all the rules are invertible, as in labelled
calculi. In the usual unlabelled sequent calculus for K the box rule is not
invertible, and one failed branch is not enough to obtain a countermodel.

## The ideas

### 1. Respecting a rule

A *signed structure* has worlds, a relation, and marks telling which formulas
are declared true and which are declared false at each world. The marks may be
incomplete, and nothing forces them to be coherent. Kripke models, single
sequents, and limits of infinite branches are all signed structures.

A structure *realizes* a sequent if labels can be sent to worlds so that edges
go to edges, formulas on the left are marked true, and formulas on the right are
marked false. It *respects* a rule if every realization of the conclusion
extends to a realization of some premise.

This single definition has two faces:

| The structure is | Respecting the rules means |
| --- | --- |
| a Kripke model | the rules are sound in it |
| a leaf, or the limit of a branch | it is saturated |

Completeness then says that a sequent is underivable iff some structure
respecting the rules realizes it. Kripke models need not be mentioned
(`derivable_K_iff_no_respecting`).

### 2. The candidate of a leaf

Every leaf, saturated or not, has a *candidate* countermodel: its worlds are the
labels, its edges the relational atoms, and an atom is true at a label iff the
leaf has it there on the left. If the candidate refutes the leaf, it refutes the
root, and the search can stop, even if some rule still applies.

If the candidate fails, this is because of an *error*: a formula on the left
that is false in the candidate, or one on the right that is true. An error of
minimal size tells which rule to apply next. The step always adds something new,
and the search that repairs smallest errors always terminates in K, however they
are chosen. It needs no loop check, no fairness condition, and no agenda.

As a consequence, every sequent has a finite open derivation in K whose open
leaves are all countermodels, and which is a proof when it has none. Section 5
extends this to other logics, with a different candidate.

### 3. A saturated branch encodes an interval of models

Keep the worlds and the marks of a saturated structure, and let the relation
vary. The relations that still give a countermodel are exactly those between two
bounds:

* from above, `x` may see `y` only if every `A` with `□A` marked true at `x` is
  marked true at `y`;
* from below, every `□A` marked false at `x` needs a successor of `x` where `A` is
  marked false.

The edges recorded on the branch are only one point of this interval. This
separates two problems that are often solved together: searching, which is the
same for all logics, and choosing a relation with the required properties, which
depends on the logic.

### 4. GL and Grz

Both logics use a box-right rule with a *guard*: from `xRy, y:G(A), Γ ⇒ Δ, y:A`
with `y` fresh, infer `Γ ⇒ Δ, x:□A`.

| Logic | Guard `G(A)` | Relation chosen in the interval |
| --- | --- | --- |
| K | none | the edges of the branch |
| GL | `□A` | transitive closure of the witness steps |
| Grz | `□(A → □A)` | reflexive transitive closure of the *necessary* witness steps |

A witness step goes from a world with a false `□A` to the witness created for it.
It is unnecessary when `A` is already false at the first world, which is then its
own witness.

For Grz the choice cannot be avoided. Every fair branch starting from
`0:□¬□p ⇒` contains an infinite chain of distinct labels: each new label `x`
gets `¬□p` on the left, hence `□p` on the right, hence a new successor. So the
relation of the branch is not a relation of a Grz frame (argued by hand). For GL
the relation of the branch would do, provided that the root has no relational
atoms (argued by hand); the proof does not use this.

### 5. One relation for six logics

In section 4 the relation is chosen on the limit of an infinite branch. On a
finite leaf it can be *computed*, by one rule that serves six logics:

| Frames | no condition | transitive | transitive, no infinite chain of distinct worlds |
| --- | --- | --- | --- |
| any | K | K4 | GL |
| reflexive | T | S4 | Grz |

The rule looks at what the labels know. Formulas on the left count as true, those
on the right as false. Call *recorded* the edges of the leaf, closed under
reflexivity and transitivity when the logic requires them.

* A label has *received* `A` if a recorded edge leads to it from a label where
  `□A` is true.
* A label *sends* what a new successor would receive from it: the formulas `A`
  with `□A` true there and, in the transitive logics, all that it has received.

> `x` sees `y` if and only if `y` has received all that `x` sends. In GL and Grz, if
> `x` and `y` send the same formulas, there must also be a recorded edge from `x`
> to `y`.

This gives a new candidate countermodel for every leaf.

* **Edges are only added.** What `x` sends arrives wherever its recorded edges
  lead, so none of them is lost. Closing a loop means adding an edge, and this is
  so in all six logics. Nothing has to be removed for GL and Grz either: section 4
  leaves out some edges because an infinite branch may contain infinite chains,
  and a finite leaf does not.
* **The candidate is a finite frame of the logic**, whether or not the leaf is
  finished. For GL and Grz this is due to the second sentence of the rule. Two
  labels that see each other send the same formulas; then they are linked by
  recorded edges, which lead from older labels to newer ones.
* **A witness need not be a recorded successor.** Let `□A` be false at `x`. Any
  label will do where `A` is false and that has received all that `x` sends. In GL
  it must also send `A`, and in Grz `A → □A`; the guard ensures this for a new
  label. If `x` and such a witness send the same formulas, the edge between them
  may be missing. In GL this cannot happen, because `A` would be true at the
  witness, where it is false. In Grz `A` is then false at `x` too, which is its own
  witness.

The last point gives a **loop check**: a false `□A` at `x` gets a new label only if
no label already present can be its witness. This depends only on a pair, formed
by the set of formulas that `x` sends and by `A`. There are finitely many pairs, and
a pair that has a witness keeps it, because labels can only learn more. So the
search creates finitely many labels. It terminates *in whatever order the rules are
applied*, provided that each step contributes something new.

As a consequence, in all six logics every formula has a finite open derivation in
which each open leaf gives a finite countermodel, and which is a proof when there
are no open leaves.
A formula that is not derivable, and that has `k` distinct boxed subformulas, has a
countermodel with at most `1 + k·2^k` worlds; for Grz the bound is `1 + k·4^k`.

Two leaves show the rule at work. They are checked in
[`Examples.lean`](Examples.lean).

* **Löb's axiom in K4.** The search stops at the leaf
  `0R1, 0:□(□p → p) ⇒ 1:p, 1:□p`. The recorded edge alone does not give a
  countermodel: `1` has no successors, so `□p` would be true there. But `1` has
  received `□p → p`, which is all that it sends. So `1` sees itself, and `□p` is
  false there.
* **The formula `¬□¬□p` in S4 and in Grz.** In S4 the search stops at the leaf
  `0R0, 0R1, 1R1, 0:□¬□p ⇒ 1:p, 1:□p`. Both labels send `¬□p`, and both have
  received it, so they see each other: the candidate is a cluster of two worlds. In
  Grz the candidate of the same leaf is the chain `0 < 1`, because no recorded edge
  leads from `1` to `0`. Both candidates are countermodels.

In K4 and S4 the recorded edges are not enough in general, however large the leaf. The
search creates labels in increasing order, so the recorded edges of a leaf of K4 form
a finite frame of GL, and those of a leaf of S4 a finite frame of Grz. Löb's axiom
holds in the former, and the axiom of Grz, `□(□(p → □p) → p) → p`, in the latter. To
refute them in K4 and in S4, some edge must be added.

## What is proved

| Result | Theorem | File |
| --- | --- | --- |
| The two readings, for abstract rule systems | `OpenDer.two_readings` | [`Cover`](Cover.lean) |
| Underivability is the greatest fixed point dual to derivability | `not_cover_iff_pos`, `not_derivable_iff_pos` | [`Cover`](Cover.lean) |
| The two readings for K, T, B | `two_readings_K`, `_T`, `_B` | [`Readings`](Readings.lean) |
| The two readings for any guard and any Horn frame conditions | `two_readings_KGH` | [`Guarded`](Guarded.lean) |
| The two readings for GL and Grz | `two_readings_GL`, `_Grz` | [`GL`](GL.lean), [`Grz`](Grz.lean) |
| A leaf refuted by its candidate refutes the root | `root_refuted_of_leaf` | [`Readings`](Readings.lean) |
| If the candidate fails, a smallest error gives a productive step | `exists_repair`, `Repair.adds_something` | [`Guided`](Guided.lean) |
| The guided search terminates in K | `repair_wellFounded` | [`NormalForm`](NormalForm.lean) |
| Normal form for K | `normal_form`, `normal_form_tree` | [`NormalForm`](NormalForm.lean) |
| The relation of section 5 lies in the interval, if whatever has been received is true and false boxes have witnesses | `Signed.Local.informed` | [`Information`](Information.lean) |
| The candidate of section 5 is a finite frame of the logic, for every leaf | `Mode.candidate_mem` | [`FiniteFrames`](FiniteFrames.lean) |
| The recorded edges alone refute no formula derivable in GL, for leaves of K4, or in Grz, for leaves of S4 | `K4_recorded`, `S4_recorded` | [`FiniteFrames`](FiniteFrames.lean) |
| A finished leaf is refuted by its candidate of section 5 | `Mode.Finished.selfRefuting` | [`Finished`](Finished.lean) |
| If the candidate of section 5 fails, the search with a loop check has something new to do | `Mode.exists_useful` | [`LoopCheck`](LoopCheck.lean) |
| The search with a loop check terminates, in any order | `Mode.useful_wellFounded` | [`LoopCheck`](LoopCheck.lean) |
| Normal form for K, T, K4, S4, GL, and Grz, with a bound on the countermodels | `Mode.IsCalculus.normal_form_tree`, `Mode.bound_eq`, `Mode.bound_le` | [`FiniteFrames`](FiniteFrames.lean), [`LoopCheck`](LoopCheck.lean) |
| The interval of models | `Signed.Local.interval` | [`Interval`](Interval.lean) |
| The interval contains a GL frame, or a Grz frame | `exists_GL`, `exists_Grz` | [`GL`](GL.lean), [`Grz`](Grz.lean) |
| Limits of fair branches satisfy the Hintikka clauses, for all the calculi | `FairBranch.hintikka` | [`Branch`](Branch.lean) |
| Completeness for labelled sequents: K, T, B, D | `K_iff`, `T_complete`, `B_complete`, `D_iff` | [`Completeness`](Completeness.lean), [`Serial`](Serial.lean) |
| Soundness and completeness for any set of Horn frame conditions | `KH_iff` | [`Horn`](Horn.lean) |
| Soundness and completeness for formulas, for K, T, D, K4, KB, B, S4, S5, GL, and Grz | `K_formula`, …, `Grz_formula` | [`Systems`](Systems.lean) |
| Soundness and completeness for *finite* frames, for K, T, K4, S4, GL, and Grz | `Mode.IsCalculus.derivable_iff`, `K_finite`, …, `Grz_finite` | [`FiniteFrames`](FiniteFrames.lean) |
| The labelled and the axiomatic calculus prove the same formulas, for K and T | `K_axiomatic`, `T_axiomatic` | [`FiniteFrames`](FiniteFrames.lean) |

`exists_KHintikka` in [`Completeness`](Completeness.lean) is the saturation lemma
that `LabelledKCompleteness.lean` leaves as remaining work, in the form stated
there.

### Limits of these results

* Completeness for finite frames, as in HOL Light, is proved for K, T, K4, S4, GL,
  and Grz. For D, KB, B, S5, and the other systems, completeness still asks for
  validity in all the frames of the class whose worlds are natural numbers.
* For GL and Grz the relational atoms of the sequent must lead to larger labels
  (`Mode.Ordered`). Formulas have none, so nothing is lost for them. For GL some
  restriction is necessary: `0R0 ⇒` is valid but not derivable (last example in
  [`Examples.lean`](Examples.lean)).
* The link with the axiomatic calculi is proved for K and T only. For the other
  logics the completeness of the axiomatic calculi is not available in Lean yet.
* Both searches, the guided one for K and the one with a loop check, are relations
  between sequents, not executable functions.

## How to add a logic

1. For each new rule, check that the intended models respect it (soundness) and
   that they reflect it (invertibility). Rules that only add relational atoms
   are reflected by every structure. The two readings then follow from
   `two_readings`.
2. For completeness, provide the new rules as extra moves of a fair branch
   (`ExtraMoves`), or as a guard.
3. If the relation of the branch is not in the frame class, choose another one in
   the interval (`Local.interval`, `Hintikka.shrink`).
4. For finite countermodels, adapt the rule of section 5: what a label sends
   (`Signed.sent`) and when it sees another (`Signed.Informed`). For a different
   calculus of one of the six logics it is enough to prove `Mode.IsCalculus`.

For frame conditions given by Horn clauses, the first three steps are already done,
by `two_readings_KGH` and `KH_iff`. This covers more systems than those listed in
[`Systems`](Systems.lean), for example K45 and KB5. [`Serial`](Serial.lean) shows
the steps for a condition that is not a Horn clause.

## Implementation choices

* An open derivation is an ordinary raw proof tree, valid for the calculus
  extended with a rule `"open"` that accepts any sequent (`withOpen`). No new type
  of trees is needed.
* `Cover` is the version without trees, used in the arguments about proof search.
  `exists_tree_of_cover` turns it into a raw tree.
* Sequents are made of multisets, but occurrences (`Has`, `Marked`) and signed
  structures ignore multiplicities.
* The tasks of a fair branch are those of
  [`LabelledKSearch.lean`](../LabelledKSearch.lean). An enumeration that visits
  each task infinitely often (`exists_fair`) decides their order, so the agenda of
  [`LabelledKAgenda.lean`](../LabelledKAgenda.lean) is not used.
* Formulas disappear from a sequent when they are decomposed. `Supported` says that
  the formulas now present still guarantee a given one. This is what "true" and
  "false" mean in section 5.
* The rule of section 5 asks that `y` has *received* certain formulas, not that they
  are true there. For this reason recorded edges are never lost, and the candidate is
  a frame of the logic even when the leaf is not finished.

Nothing here translates HOL Light code. The nearest relatives are the following;
the `-- HOL:` notes in the source files mention a few more.

| HOL Light | Here |
| --- | --- |
| `HOLMS_COLLECT_COUNTERMODEL` ([`gen_decid.ml`](../../../gen_decid.ml)), which reads as a countermodel a goal on which the search is stuck | `ofSequent`, `SelfRefuting` |
| `MATCH_BOX_RIGHT_MODIFIED_TAC` ([`gl_decid.ml`](../../../gl_decid.ml)) | `GuardStep` with the guard `loeb` |
| `HOLDS_BOX_EQ` ([`gl_decid.ml`](../../../gl_decid.ml)) | `GLFrame.witnesses` |
| `loop_witness`, `MATCH_BOX_RIGHT_LOOP_TAC` ([`gen_decid.ml`](../../../gen_decid.ml)), derived from the definitions here | `Mode.Served`, `Mode.Useful` |
| `HOLDS_NNFC_UNFOLD` ([`gen_decid.ml`](../../../gen_decid.ml)) | `agrees_iff_pieces` |
| `GEN_TRUTH_LEMMA` ([`gen_completeness.ml`](../../../gen_completeness.ml)) | `Signed.Hintikka.truth` |
| `K4_STANDARD_REL` ([`k4_completeness.ml`](../../../k4_completeness.ml)), `S4_STANDARD_REL` ([`s4_completeness.ml`](../../../s4_completeness.ml)), `GL_STANDARD_REL` ([`gl_completeness.ml`](../../../gl_completeness.ml)), `S4GRZ_STANDARD_REL` ([`grz_boolos.ml`](../../../grz_boolos.ml)), which compare the true boxes of maximal consistent lists | `Signed.Informed` |

## Open questions

1. **Finite normal forms for the other logics.** Section 5 covers K, T, K4, S4, GL,
   and Grz. Its loop check relies on one fact: a witness can only learn more, and
   this does no harm. With a symmetric or Euclidean condition information also flows
   backwards. Then labels have to be compared in both directions, as in the standard
   relations of KB, B, K45, KB5, and S5 in HOL Light, and a witness that learns
   something new may be lost.

   For these logics the recorded edges, closed under the frame conditions, should be
   enough, and the search should terminate for other reasons (argued by hand, and
   tested on random formulas). For KB and B the modal depth bounds the labels. For
   K45, KB5, and S5 each cluster needs at most one new label for each box, so a
   formula with `k` boxed subformulas has a countermodel with at most `1 + k` worlds.
   For D the rule of section 5 still works, with one more kind of pair to be served:
   a label without successors needs one, unless some label has received all that it
   sends. Is there a formulation that includes all these logics?
2. **Which frame classes are reachable?** Give a condition on a class of frames
   under which the interval of every structure respecting the rules contains a
   relation of the class.
3. **An executable search.** Turn the search of section 5 into a function on
   sequents represented by lists, returning either a proof tree or a finite
   countermodel. Any strategy will do, because the steps terminate in whatever order.
4. **Back to HOL Light** (idea). The HOL Light procedures work on goals of the form
   `holds (W,R) V p w`. If each tactic also recorded the inverse of its rule, a
   partial run would produce a theorem `S ⟺ L₁ ∧ … ∧ Lₙ`. A countermodel found at a
   leaf would then be transported to the goal by that theorem.

   A smaller step is done: the procedures for K4 and S4 use the loop check of
   section 5 (`MATCH_BOX_RIGHT_LOOP_TAC` in [`gen_decid.ml`](../../../gen_decid.ml)).
   It decides when to stop and which edges to add: only those that false boxes need,
   closed under transitivity, and not all those that the rule allows. The countermodel
   is certified as before, so nothing new had to be proved.

   Without the loop check the search stopped only at a fixed number of worlds, and
   added no edges. It failed on some theorems, such as `□◇p → □□◇p` in K4, an
   instance of axiom 4. It also gave no countermodel for the formulas below.

   | Formula | Logic | Limit on the worlds | Countermodel with the loop check |
   | --- | --- | --- | --- |
   | Löb's axiom | K4 | 32 | the two worlds of section 5 |
   | the axiom of Grz | S4 | 128 | a cluster of two worlds |
   | `□◇p → ¬□◇q` | S4 | 4096 | three worlds, two of them in a cluster |

   For the first two formulas no limit is large enough, by the last remark of
   section 5. For the third one the search kept creating worlds for the same false
   box, and never got to the other one. (For the two formulas of S4 this was tested
   with a limit of 7 worlds.)

   On the branch `main`, the procedures for B and S5 use a simpler check
   (`MATCH_BOX_RIGHT_SUCC_TAC`): a false box gets a new world only if it has no
   witness among the successors. No edge has to be added, as expected from
   question 1. Without this check the search gave no answer in reasonable time on
   `□◇p → □□◇p` in S5, and found a countermodel with 128 worlds for `¬□□◇p` in B,
   where two are enough.
5. **Links with the rest of HOLMS.** Relate the labelled calculi to the axiomatic
   ones beyond K and T. For K4, S4, GL, and Grz only the completeness of the
   axiomatic calculi is missing in Lean. For the other logics completeness for
   finite frames is missing too (question 1).
6. **A topological reading** (idea). Rules are covers, open derivations are finite
   covers, infinite branches are points, and completeness says that there are
   enough points. `Cover` and `Pos` in [`Cover`](Cover.lean) are the first step.

## Module map

A module depends only on modules that precede it in the table.

| Module | Content |
| --- | --- |
| [`Cover`](Cover.lean) | open derivations and refutations for abstract rule systems |
| [`Respect`](Respect.lean) | signed structures, respecting a rule, Hintikka clauses, truth lemma |
| [`Interval`](Interval.lean) | the interval of models |
| [`Readings`](Readings.lean) | open derivations as raw proof trees, the two readings, candidates |
| [`Branch`](Branch.lean) | guards, extra moves, fair branches and their limits |
| [`Completeness`](Completeness.lean) | completeness for K, T, B |
| [`Horn`](Horn.lean) | frame conditions given by Horn clauses |
| [`Serial`](Serial.lean) | the logic D |
| [`Uniform`](Uniform.lean) | propositional rules in uniform notation, closure of a sequent |
| [`Guided`](Guided.lean) | errors of the candidate and the guided search |
| [`NormalForm`](NormalForm.lean) | termination of the guided search and normal form for K |
| [`Guarded`](Guarded.lean) | calculi with a guarded box-right rule |
| [`GL`](GL.lean), [`Grz`](Grz.lean) | the two provability logics |
| [`Systems`](Systems.lean) | ten modal systems, for formulas |
| [`Information`](Information.lean) | what worlds receive and send, the relation of section 5 |
| [`Finished`](Finished.lean) | the candidate of a leaf for six logics, finished leaves |
| [`LoopCheck`](LoopCheck.lean) | the search with a loop check: termination, normal form, bounds |
| [`FiniteFrames`](FiniteFrames.lean) | completeness for finite frames, limits of the recorded edges, link with the axiomatic calculi for K and T |
| [`Examples`](Examples.lean) | the smallest example, the leaves of section 5, and checks that the theorems are not vacuous |

## Relation to the literature

Most ingredients are known. In particular, Negri (2009) already observes that the
rules of a labelled calculus, applied backwards, give equivalent conditions, and
proves completeness uniformly for a wide class of frame conditions. The search
for related work was not exhaustive. In it we did not find:

* one definition that yields both soundness and saturation for labelled modal
  calculi (section 1 above);
* the separation between a search that is the same for all logics and the later
  choice of a relation in an interval (section 3). In the works of Negri and of
  Dyckhoff and Negri cited below, the conditions that ensure a good countermodel
  are part of the search;
* a single rule for the relation of finite countermodels that includes GL and Grz
  (section 5). For K, T, K4, and S4 the paper by Garg, Genovese, and Negri cited
  below has a similar construction.

### Read in the relevant parts

* S. Negri, *Kripke completeness revisited*, in Acts of Knowledge: History,
  Philosophy and Logic, College Publications, 2009, available from
  [the author's page](https://sites.google.com/view/saranegri/home/publications).
  A failed search gives a countermodel, for all the frame conditions expressed by
  geometric rules (Theorem 5.4). `KH_iff` and `D_iff` follow this method.
* S. Negri, [*On the duality of proofs and countermodels in labelled sequent
  calculi*](https://link.springer.com/chapter/10.1007/978-3-642-40537-2_2),
  TABLEAUX 2013. The closest in spirit: rules preserve countermodels because they
  are invertible, so a terminal node of a failed search gives a countermodel.
* S. Negri, *Proofs and countermodels in non-classical logics*, Logica
  Universalis 8 (2014), available from the same page. The rule for GL (R□-L), with a
  decision procedure (Theorem 5.5); finite countermodels for intuitionistic logic
  obtained by adding edges (section 3.1).
* D. Garg, V. Genovese, S. Negri, [*Countermodels from sequent calculi in
  multi-modal logics*](https://people.mpi-sws.org/~dg/papers/lics12-tr.pdf), LICS
  2012 (technical report). The closest relative of section 5. A false box at a label
  is not decomposed if some label that precedes it in the search has all its
  formulas; the countermodel is obtained by adding edges according to the same
  comparison. The method covers K, T, K4, S4, and their combinations with D, with
  several modalities, on a classical or an intuitionistic basis. GL and Grz are not
  treated, and symmetry is a declared limit of the method (section 4 there).
* R. Dyckhoff and S. Negri, [*A cut-free sequent system for Grzegorczyk logic,
  with an application to the Gödel–McKinsey–Tarski
  embedding*](https://doi.org/10.1093/logcom/ext036), Journal of Logic and
  Computation 26 (2016). The rule for Grz (R□Z), and the fact that it cannot be
  applied twice to the same formula along a chain.
* R. Goré, [*Tableau methods for modal and temporal
  logics*](https://www.inf.ufpr.br/marcos/ci311/Gore_Tableau_methods_for_modal_and_temporal_logics.pdf),
  draft of a chapter of the Handbook of Tableau Methods. Model graphs, attributed
  there to Rautenberg (section 4.11.2), whose conditions are the two bounds of the
  interval; the constructions for GL and Grz (section 4.16).
* P. Hancock and P. Hyvernat, [*Programming interfaces and basic
  topology*](https://arxiv.org/pdf/0905.4063v1). The pair of least and greatest
  fixed points, and their interaction, used in `Cover`.
* M. Coste, H. Lombardi, M.-F. Roy, [*Dynamical method in algebra: effective
  Nullstellensätze*](https://arxiv.org/pdf/1701.05794), Annals of Pure and Applied
  Logic 111 (2001). Trees of partial structures as proofs, an algebraic relative
  of open derivations.
* J. Blanchette, A. Popescu, D. Traytel, [*Soundness and completeness proofs by
  coinductive
  methods*](https://www21.in.tum.de/~traytel/papers/jar16-fol_completeness/compl2.pdf).
  Fair infinite derivation trees in a proof assistant.
* A. V. Gheorghiu and D. J. Pym, [*Semantic foundations of reductive
  reasoning*](https://arxiv.org/pdf/2412.14758) (2025). A semantics for the search
  for proofs, rather than for finished proofs.

### Known only from abstracts or excerpts

* A. Heuerding, M. Seyfried, H. Zimmermann, [*Efficient loop-check for backward
  proof search in some non-classical propositional
  logics*](https://link.springer.com/chapter/10.1007/3-540-61208-4_14), TABLEAUX
  1996. Loop checks for T, S4, and other logics.
* O. Gasquet, A. Herzig, M. Sahade, *Terminating modal tableaux with simple
  completeness proof*, Advances in Modal Logic 2006, cited by Garg, Genovese, and
  Negri. Decision procedures that include symmetric and Euclidean conditions,
  probably relevant to question 1.
* G. Fellin and S. Negri, [*A terminating intuitionistic
  calculus*](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/terminating-intuitionistic-calculus/5EFDD1E7D81E7C5AA9D9E824933FECCC),
  Journal of Symbolic Logic 90 (2025). Finite countermodels for intuitionistic logic,
  based on frames for Grz.
* S. Valentini, [*Every countably presented formal topology is spatial,
  classically*](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/issue/55C77C18B9FD9EBFD7192F091A18E711),
  probably the topological form of `generic_branch`.
* M. Basaldella and K. Terui, [*On the meaning of logical
  completeness*](https://arxiv.org/abs/1011.1625), proofs and models as
  interacting objects in ludics.
* D. Pym and E. Ritter, [*Reductive logic and
  proof-search*](https://academic.oup.com/book/5589).
* O. Delande, D. Miller, A. Saurin, [*Proof and refutation in MALL as a
  game*](https://www.lix.polytechnique.fr/~dale/papers/apal-games.pdf).
* R. Goré and C. Kikkert, [*CEGAR-Tableaux: improved modal satisfiability via
  modal clause-learning and
  SAT*](https://link.springer.com/chapter/10.1007/978-3-030-86059-2_5), TABLEAUX
  2021. Search guided by failed candidate models, probably the closest to the
  guided search of section 2.
* V. Goranko, G. Pulcini, T. Skura, [*Refutation systems: an overview and some
  applications to philosophical
  logics*](https://link.springer.com/chapter/10.1007/978-981-15-2221-5_9).
* M. Girlando, R. Kuznets, S. Marin, M. Morales, L. Straßburger,
  [*Intuitionistic S4 is decidable*](https://arxiv.org/pdf/2304.12094).
