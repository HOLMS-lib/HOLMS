import HOLMS.LabelledKSearch
import HOLMS.OpenDerivations.Cover
import HOLMS.OpenDerivations.Respect

/-!
# Fair branches and their limits

From an underivable sequent, `generic_branch` produces an infinite branch that
performs every search task infinitely often. The limit of the branch, namely
the union of its stages, is a signed structure satisfying the Hintikka clauses
(`FairBranch.hintikka`). The module proves this once for all the calculi of the
folder, which differ from K in two respects only.

* The box-right rule may add some *guard* formulas on the left at the new
  label: from `xRy, y:G(A), Γ ⇒ Δ, y:A` with `y` fresh, infer `Γ ⇒ Δ, x:□A`.
  No guard gives K, the guard `□A` gives GL, and `□(A → □A)` gives Grz.
* There may be *extra moves*, that is, open derivations that only add items to
  a sequent, such as the relational rules for T and B.

The search tasks are those of `HOLMS.LabelledKSearch`. No agenda is needed: the
order of the tasks is any enumeration visiting each of them infinitely often.

This module is a Lean-specific development with no direct counterpart in HOL
Light. The guarded box-right rule is the explicit form of the step made by
`MATCH_BOX_RIGHT_MODIFIED_TAC` (`gl_decid.ml`) in the case of GL.
-/

namespace HOLMS.OpenDerivations
open HOLMS.Labelled

/-! ## Calculi as abstract rule systems -/

/-- The backward steps of a calculus, in the form expected by `Cover`. -/
-- HOL: no direct counterpart; one step of backward proof search.
def back (C : Calculus) (s : Sequent) (ps : List Sequent) : Prop := ∃ rule, C.step rule ps s

/-- An open derivation without open leaves is a derivation, and conversely. -/
-- HOL: no direct counterpart; relates `Cover` to `Derivable`.
theorem cover_empty_iff {C : Calculus} {s : Sequent} :
    Cover (back C) ∅ s ↔ Derivable C s := by
  constructor
  · intro h
    induction h with
    | hole h => exact h.elim
    | step h _ ih => obtain ⟨rule, h⟩ := h; exact Derivable.ofStep h ih
  · rintro ⟨t, ht, rfl⟩
    induction ht with
    | node step _ ih => exact .step ⟨_, step⟩ (by simpa using ih)

/-! ## Items of a sequent -/

/-- An item that may occur in a sequent. -/
-- HOL: no direct counterpart; common type for the atoms and the formulas of a sequent.
inductive Occ where
  -- A relational atom.
  -- HOL: no direct counterpart; relational atom as an item.
  | rel (a : RelAtom)
  -- A formula on the left.
  -- HOL: no direct counterpart; antecedent formula as an item.
  | left (φ : LFormula)
  -- A formula on the right.
  -- HOL: no direct counterpart; succedent formula as an item.
  | right (φ : LFormula)

/-- The item occurs in the sequent, with any multiplicity. -/
-- HOL: no direct counterpart; occurrence of an item in a sequent.
def Has (s : Sequent) : Occ → Prop
  | .rel a => a ∈ s.relations
  | .left φ => φ ∈ s.left
  | .right φ => φ ∈ s.right

/-- Every label of a sequent is below the canonical fresh label. -/
-- HOL: no direct counterpart; freshness helper for the rules that introduce a label.
theorem lt_fresh {s : Sequent} {l : Label} (h : l ∈ s.labels) : l < s.fresh :=
  Nat.lt_succ_of_le (Finset.le_sup (f := id) h)

/-- The only item that a task removes, if any. -/
-- HOL: no direct counterpart; record of the item that a task removes.
def consumed : KTask → Option Occ
  | .identity _ _ | .falsumLeft _ | .verumRight _ | .boxLeft _ _ _ => none
  | .verumLeft x => some (.left ⟨x, .verum⟩)
  | .falsumRight x => some (.right ⟨x, .falsum⟩)
  | .negLeft x a => some (.left ⟨x, .neg a⟩)
  | .negRight x a => some (.right ⟨x, .neg a⟩)
  | .conjLeft x a b => some (.left ⟨x, .conj a b⟩)
  | .conjRight x a b => some (.right ⟨x, .conj a b⟩)
  | .disjLeft x a b => some (.left ⟨x, .disj a b⟩)
  | .disjRight x a b => some (.right ⟨x, .disj a b⟩)
  | .impLeft x a b => some (.left ⟨x, .imp a b⟩)
  | .impRight x a b => some (.right ⟨x, .imp a b⟩)
  | .iffLeft x a b => some (.left ⟨x, .iff a b⟩)
  | .iffRight x a b => some (.right ⟨x, .iff a b⟩)
  | .boxRight x a => some (.right ⟨x, .box a⟩)

/-- The consumed item determines the task. -/
-- HOL: no direct counterpart; helper for `processed_guarded`.
theorem consumed_inj {t t' : KTask} {o : Occ} (h : consumed t = some o)
    (h' : consumed t' = some o) : t = t' := by
  cases t <;> simp only [consumed, reduceCtorEq, Option.some.injEq] at h <;> subst h <;>
    cases t' <;> simp_all [consumed]

/-- No task removes a relational atom. -/
-- HOL: no direct counterpart; persistence of relational atoms.
theorem consumed_ne_rel (a : RelAtom) (t : KTask) : consumed t ≠ some (.rel a) := by
  cases t <;> simp [consumed]

/-- A reduction keeps every item but the one it consumes. -/
-- HOL: no direct counterpart; persistence of items under the reductions of K.
theorem reduction_persists {t : KTask} {s p : Sequent} {ps : List Sequent}
    (h : KReduction t s ps) (hp : p ∈ ps) {o : Occ} (ho : Has s o) :
    Has p o ∨ consumed t = some o := by
  cases h <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hp <;>
    (try rcases hp with rfl | rfl) <;> cases o <;>
    simp_all [Has, consumed] <;> tauto

/-! ## Reductions with a guarded box-right rule -/

/-- A guard tells which formulas, besides the relational atom, the box-right
rule for `□A` adds on the left at the new label. -/
-- HOL: no direct counterpart; generalizes the hypothesis introduced by
-- `MATCH_BOX_RIGHT_MODIFIED_TAC` (`gl_decid.ml`).
abbrev Guard := Form → List Form

/-- The guard of the ordinary box-right rule. -/
-- HOL: no direct counterpart; guard of K and of its extensions by relational rules.
def noGuard : Guard := fun _ => []

/-- The guard formulas for `a`, all labelled by `y`. -/
-- HOL: no direct counterpart; labelled form of a guard.
def guardAt (G : Guard) (y : Label) (a : Form) : Multiset LFormula :=
  ((G a).map (LFormula.mk y) : List LFormula)

/-- Membership in the labelled guard. -/
-- HOL: no direct counterpart; membership lemma for `guardAt`.
theorem mem_guardAt {G : Guard} {y a} {φ : LFormula} :
    φ ∈ guardAt G y a ↔ φ.label = y ∧ φ.formula ∈ G a := by
  obtain ⟨z, b⟩ := φ
  simp only [guardAt, Multiset.mem_coe, List.mem_map, LFormula.mk.injEq]
  constructor
  · rintro ⟨c, hc, rfl, rfl⟩; exact ⟨rfl, hc⟩
  · rintro ⟨rfl, hb⟩; exact ⟨b, hb, rfl, rfl⟩

/-- The reductions of `KReduction`, with the box-right rule guarded by `G`. -/
-- HOL: no direct counterpart; search steps of the calculi with a guard.
inductive GuardedReduction (G : Guard) : KTask → Sequent → List Sequent → Prop
  -- Every task but box-right is reduced as in K.
  -- HOL: no direct counterpart; reductions shared with K.
  | base {t s ps} (h : KReduction t s ps) (ht : ∀ x a, t ≠ .boxRight x a) :
      GuardedReduction G t s ps
  -- Box-right introduces a fresh label carrying the guard.
  -- HOL: no direct counterpart; guarded box-right reduction.
  | guard (r g d) (x y a) (fresh : y ∉ (Sequent.mk r g (⟨x, .box a⟩ ::ₘ d)).labels) :
      GuardedReduction G (.boxRight x a) ⟨r, g, ⟨x, .box a⟩ ::ₘ d⟩
        [⟨⟨x, y⟩ ::ₘ r, guardAt G y a + g, ⟨y, a⟩ ::ₘ d⟩]

namespace GuardedReduction

/-- Guards only matter for box-right. -/
-- HOL: no direct counterpart; inversion of `GuardedReduction` outside box-right.
theorem toBase {G : Guard} {t s ps} (h : GuardedReduction G t s ps)
    (ht : ∀ x a, t ≠ .boxRight x a) : KReduction t s ps := by
  cases h with
  | base h _ => exact h
  | guard r g d x y a _ => exact (ht x a rfl).elim

/-- A guarded reduction keeps every item but the one it consumes. -/
-- HOL: no direct counterpart; persistence of items under guarded reductions.
theorem persist {G : Guard} {t s ps p} (h : GuardedReduction G t s ps) (hp : p ∈ ps) {o : Occ}
    (ho : Has s o) : Has p o ∨ consumed t = some o := by
  cases h with
  | base h _ => exact reduction_persists h hp ho
  | guard r g d x y a _ =>
      obtain rfl := List.mem_singleton.mp hp
      cases o <;> simp_all [Has, consumed]
      all_goals tauto

/-- Without a guard, every reduction is a step of any calculus including K. -/
-- HOL: no direct counterpart; the unguarded search steps are steps of the calculus.
theorem back_of_noGuard {C : Calculus} [HasCore C] {t s ps}
    (h : GuardedReduction noGuard t s ps) : back C s ps := by
  cases h with
  | base h _ => exact let ⟨rule, hstep⟩ := h.toStep; ⟨rule, HasCore.included _ _ _ _ hstep⟩
  | guard r g d x y a fresh =>
      obtain ⟨rule, hstep⟩ := (KReduction.boxRight r g d x y a fresh).toStep
      have hstep : C.step rule _ _ := HasCore.included _ _ _ _ hstep
      exact ⟨rule, by simpa [guardAt, noGuard] using hstep⟩

end GuardedReduction

/-! ## Fair branches -/

/-- Additional moves of a calculus `C`, indexed by `E`: open derivations whose
leaves contain everything that the root contains. -/
-- HOL: no direct counterpart; interface for relational rules in the construction of a branch.
structure ExtraMoves (C : Calculus) (E : Type) where
  /-- The open leaves of a move. -/
  -- HOL: no direct counterpart; outcomes of a move.
  move : E → Sequent → Set Sequent
  /-- Moves are open derivations of `C`. -/
  -- HOL: no direct counterpart; correctness of a move.
  cover : ∀ e s, Cover (back C) (move e s) s
  /-- Moves only add items. -/
  -- HOL: no direct counterpart; persistence of items under a move.
  keeps : ∀ e s, ∀ p ∈ move e s, ∀ o, Has s o → Has p o

open Classical in
/-- The outcome of carrying out a task: the premises of its reduction when the
task applies, the sequent itself otherwise. -/
-- HOL: no direct counterpart; outcome of a task, whether it applies or not.
noncomputable def perform (G : Guard) {C : Calculus} {E : Type} (X : ExtraMoves C E) :
    KTask ⊕ E → Sequent → Set Sequent
  | .inl t, s => if h : ∃ ps, GuardedReduction G t s ps then {p | p ∈ h.choose} else {s}
  | .inr e, s => X.move e s

/-- Carrying out a task is an open derivation. -/
-- HOL: no direct counterpart; correctness of `perform`.
theorem perform_cover {G : Guard} {C : Calculus}
    (hC : ∀ {t s ps}, GuardedReduction G t s ps → back C s ps)
    {E : Type} (X : ExtraMoves C E) (t s) : Cover (back C) (perform G X t s) s := by
  rcases t with t | e
  · by_cases h : ∃ ps, GuardedReduction G t s ps
    · refine .step (hC h.choose_spec) fun p hp => .hole ?_
      simpa [perform, h] using hp
    · exact .hole (by simp [perform, h])
  · exact X.cover e s

/-- An infinite branch on which every task and every extra move is carried out
infinitely often. -/
-- HOL: no direct counterpart; infinite branch from which a countermodel is read off.
structure FairBranch (G : Guard) {C : Calculus} {E : Type} (X : ExtraMoves C E)
    (f : ℕ → Sequent) : Prop where
  /-- Every task is considered again after any stage. -/
  -- HOL: no direct counterpart; fairness for the tasks.
  task : ∀ t s, ∃ m, s ≤ m ∧ ((∃ ps, GuardedReduction G t (f m) ps ∧ f (m + 1) ∈ ps) ∨
    ¬∃ ps, GuardedReduction G t (f m) ps)
  /-- Every extra move is made again after any stage. -/
  -- HOL: no direct counterpart; fairness for the extra moves.
  extra : ∀ e s, ∃ m, s ≤ m ∧ f (m + 1) ∈ X.move e (f m)
  /-- An item only disappears when its own task is carried out. -/
  -- HOL: no direct counterpart; persistence of items along the branch.
  keep : ∀ n o, Has (f n) o → Has (f (n + 1)) o ∨
    ∃ t ps, GuardedReduction G t (f n) ps ∧ f (n + 1) ∈ ps ∧ consumed t = some o
  /-- Nothing else happens on the branch. -/
  -- HOL: no direct counterpart; description of a single step of the branch.
  next : ∀ n, (∃ t ps, GuardedReduction G t (f n) ps ∧ f (n + 1) ∈ ps) ∨ f (n + 1) = f n ∨
    ∃ e, f (n + 1) ∈ X.move e (f n)

/-- Every underivable sequent starts a fair branch. -/
-- HOL: no direct counterpart; instance of `generic_branch` for labelled calculi.
theorem exists_fairBranch {G : Guard} {C : Calculus}
    (hC : ∀ {t s ps}, GuardedReduction G t s ps → back C s ps)
    {E : Type} [Countable E] (X : ExtraMoves C E) {s : Sequent} (hs : ¬Derivable C s) :
    ∃ f, f 0 = s ∧ FairBranch G X f := by
  have : Nonempty (KTask ⊕ E) := ⟨.inl (.falsumLeft 0)⟩
  obtain ⟨e, he⟩ := exists_fair (KTask ⊕ E)
  obtain ⟨f, h0, _, hf⟩ := generic_branch (R := back C) (fun n => perform G X (e n))
    (fun n s => perform_cover hC X (e n) s) (mt cover_empty_iff.mp hs)
  have red : ∀ n t, e n = .inl t → (∃ ps, GuardedReduction G t (f n) ps ∧ f (n + 1) ∈ ps) ∨
      ((¬∃ ps, GuardedReduction G t (f n) ps) ∧ f (n + 1) = f n) := by
    intro n t ht
    have := hf n
    by_cases h : ∃ ps, GuardedReduction G t (f n) ps
    · exact .inl ⟨h.choose, h.choose_spec, by simpa [perform, ht, h] using this⟩
    · exact .inr ⟨h, by simpa [perform, ht, h] using this⟩
  refine ⟨f, h0, fun t n => ?_, fun x n => ?_, fun n o ho => ?_, fun n => ?_⟩
  · obtain ⟨m, hm, hem⟩ := he (.inl t) n
    exact ⟨m, hm, (red m t hem).imp_right (·.1)⟩
  · obtain ⟨m, hm, hem⟩ := he (.inr x) n
    exact ⟨m, hm, by simpa [perform, hem] using hf m⟩
  · rcases hen : e n with t | x
    · rcases red n t hen with ⟨ps, hps, hmem⟩ | ⟨_, heq⟩
      · exact (hps.persist hmem ho).imp_right fun hc => ⟨t, ps, hps, hmem, hc⟩
      · exact .inl (heq ▸ ho)
    · exact .inl (X.keeps x _ _ (by simpa [perform, hen] using hf n) o ho)
  · rcases hen : e n with t | x
    · rcases red n t hen with ⟨ps, hps, hmem⟩ | ⟨_, heq⟩
      · exact .inl ⟨t, ps, hps, hmem⟩
      · exact .inr (.inl heq)
    · exact .inr (.inr ⟨x, by simpa [perform, hen] using hf n⟩)

/-! ## The limit of a branch -/

/-- The union of the stages of a branch, as a signed structure on labels. -/
-- HOL: no direct counterpart; signed structure read off an infinite branch.
def limit (f : ℕ → Sequent) : Signed Label where
  worlds := Set.univ
  rel x y := ∃ n, Has (f n) (.rel ⟨x, y⟩)
  pos A x := ∃ n, Has (f n) (.left ⟨x, A⟩)
  neg A x := ∃ n, Has (f n) (.right ⟨x, A⟩)

/-- The limit realizes the root of the branch, each label denoting itself. -/
-- HOL: no direct counterpart; relates the limit of a branch to its root.
theorem limit_realizes {f : ℕ → Sequent} {s : Sequent} (h0 : f 0 = s) :
    (limit f).Realizes id s :=
  ⟨fun _ => trivial, fun _ ha => ⟨0, h0 ▸ ha⟩, fun _ hφ => ⟨0, h0 ▸ hφ⟩, fun _ hφ => ⟨0, h0 ▸ hφ⟩⟩

/-- Every false box has a witness at which the guard formulas are marked true.
This is what a structure must satisfy to respect the guarded box-right rule. -/
-- HOL: no direct counterpart; clause for the guarded box-right rule.
def Signed.Witnesses {W : Type*} (X : Signed W) (G : Guard) : Prop :=
  ∀ w ∈ X.worlds, ∀ a, X.neg (.box a) w →
    ∃ v ∈ X.worlds, X.rel w v ∧ X.neg a v ∧ ∀ b ∈ G a, X.pos b v

namespace FairBranch
variable {G : Guard} {C : Calculus} {E : Type} {X : ExtraMoves C E} {f : ℕ → Sequent}

/-- An item that no task consumes stays forever. -/
-- HOL: no direct counterpart; persistence of the items that no task consumes.
theorem stays (hf : FairBranch G X f) {o : Occ} (hc : ∀ t, consumed t ≠ some o) {n : ℕ}
    (h : Has (f n) o) {m : ℕ} (hm : n ≤ m) : Has (f m) o := by
  induction m, hm using Nat.le_induction with
  | base => exact h
  | succ k _ ih =>
      rcases hf.keep k o ih with h | ⟨t, _, _, _, ht⟩
      · exact h
      · exact (hc t ht).elim

/-- Finitely many edges of the limit are all present from some stage on. -/
-- HOL: no direct counterpart; finite approximation of the edges of a limit.
theorem exists_stage (hf : FairBranch G X f) (l : List RelAtom)
    (hl : ∀ a ∈ l, (limit f).rel a.source a.target) :
    ∃ n, ∀ m, n ≤ m → ∀ a ∈ l, a ∈ (f m).relations := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih =>
      obtain ⟨n, hn⟩ := ih fun b hb => hl b (by simp [hb])
      obtain ⟨k, hk⟩ := hl a (by simp)
      refine ⟨max n k, fun m hm b hb => ?_⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hf.stays (consumed_ne_rel _) hk (le_of_max_le_right hm)
      · exact hn m (le_of_max_le_left hm) b hb

/-- A reducible item is eventually reduced by its own task. -/
-- HOL: no direct counterpart; fairness applied to a reducible item.
theorem processed_guarded (hf : FairBranch G X f) {t : KTask} {o : Occ}
    (hc : consumed t = some o) (hen : ∀ s, Has s o → ∃ ps, GuardedReduction G t s ps) {n : ℕ}
    (h : Has (f n) o) : ∃ m ps, GuardedReduction G t (f m) ps ∧ f (m + 1) ∈ ps := by
  obtain ⟨M, hM, hfair⟩ := hf.task t n
  have key : ∀ m, n ≤ m →
      Has (f m) o ∨ ∃ m ps, GuardedReduction G t (f m) ps ∧ f (m + 1) ∈ ps := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact .inl h
    | succ k _ ih =>
        rcases ih with ih | ih
        · rcases hf.keep k o ih with h | ⟨t', ps, hps, hmem, ht'⟩
          · exact .inl h
          · obtain rfl := consumed_inj hc ht'
            exact .inr ⟨k, ps, hps, hmem⟩
        · exact .inr ih
  rcases key M hM with h | h
  · rcases hfair with ⟨ps, hps, hmem⟩ | hno
    · exact ⟨M, ps, hps, hmem⟩
    · exact (hno (hen _ h)).elim
  · exact h

/-- `processed_guarded` for the tasks that are reduced as in K. -/
-- HOL: no direct counterpart; fairness for the tasks that are reduced as in K.
theorem processed (hf : FairBranch G X f) {t : KTask} {o : Occ} (hc : consumed t = some o)
    (hen : ∀ s, Has s o → ∃ ps, KReduction t s ps) {n : ℕ} (h : Has (f n) o)
    (ht : ∀ x a, t ≠ .boxRight x a := by simp) :
    ∃ m ps, KReduction t (f m) ps ∧ f (m + 1) ∈ ps := by
  obtain ⟨m, ps, hps, hmem⟩ := hf.processed_guarded hc
    (fun s hs => let ⟨ps, h⟩ := hen s hs; ⟨ps, .base h ht⟩) h
  exact ⟨m, ps, hps.toBase ht, hmem⟩

/-- A task that remains applicable from some stage on is eventually carried
out. This serves the tasks that consume nothing. -/
-- HOL: no direct counterpart; fairness for the tasks that consume nothing.
theorem performed (hf : FairBranch G X f) {t : KTask} {n : ℕ}
    (hen : ∀ m, n ≤ m → ∃ ps, KReduction t (f m) ps)
    (ht : ∀ x a, t ≠ .boxRight x a := by simp) :
    ∃ m ps, KReduction t (f m) ps ∧ f (m + 1) ∈ ps := by
  obtain ⟨M, hM, ⟨ps, hps, hmem⟩ | hno⟩ := hf.task t n
  · exact ⟨M, ps, hps.toBase ht, hmem⟩
  · exact (hno (let ⟨ps, h⟩ := hen M hM; ⟨ps, .base h ht⟩)).elim

/-- In the limit every false box has a witness carrying the guard. -/
-- HOL: no direct counterpart; saturation of the limit for the guarded box-right rule.
theorem witnesses (hf : FairBranch G X f) : (limit f).Witnesses G := by
  rintro x _ a ⟨n, hn⟩
  obtain ⟨m, _, h, hmem⟩ := hf.processed_guarded (t := .boxRight x a) rfl (fun s hs => by
    obtain ⟨d, hd⟩ := Multiset.exists_cons_of_mem hs
    obtain ⟨r, g, _⟩ := s; obtain rfl := hd
    exact ⟨_, .guard r g d x _ a (Sequent.fresh_not_mem _)⟩) hn
  suffices ∃ y, Has (f (m + 1)) (.rel ⟨x, y⟩) ∧ Has (f (m + 1)) (.right ⟨y, a⟩) ∧
      ∀ b ∈ G a, Has (f (m + 1)) (.left ⟨y, b⟩) from
    let ⟨y, h1, h2, h3⟩ := this
    ⟨y, trivial, ⟨m + 1, h1⟩, ⟨m + 1, h2⟩, fun b hb => ⟨m + 1, h3 b hb⟩⟩
  generalize f (m + 1) = p at hmem ⊢; generalize f m = s at h
  cases h with
  | base _ ht => exact (ht x a rfl).elim
  | guard r g d x y a _ =>
      simp only [List.mem_singleton] at hmem; subst hmem
      exact ⟨y, by simp [Has], by simp [Has], fun b hb =>
        Multiset.mem_add.mpr (.inl (mem_guardAt.mpr ⟨rfl, hb⟩))⟩

/-- The limit of a fair branch satisfies the Hintikka clauses. -/
-- HOL: no direct counterpart; saturation of the limit of a fair branch.
theorem hintikka (hf : FairBranch G X f) : (limit f).Hintikka := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> intro x _
  · rintro a ⟨n, hn⟩ ⟨m, hm⟩
    obtain ⟨m', _, h, hmem⟩ := hf.performed (t := .identity x (.atom a)) (n := max n m)
      fun k hk => by
        have h1 := hf.stays (by intro t; cases t <;> simp [consumed]) hn (le_of_max_le_left hk)
        have h2 := hf.stays (by intro t; cases t <;> simp [consumed]) hm (le_of_max_le_right hk)
        obtain ⟨g, hg⟩ := Multiset.exists_cons_of_mem h1
        obtain ⟨d, hd⟩ := Multiset.exists_cons_of_mem h2
        exact ⟨[], by
          have := KReduction.identity (f k).relations g d x (.atom a)
          rwa [← hg, ← hd] at this⟩
    generalize f (m' + 1) = p at hmem; generalize f m' = s at h
    cases h; simp at hmem
  · rintro ⟨n, hn⟩
    obtain ⟨m', _, h, hmem⟩ := hf.performed (t := .falsumLeft x) (n := n) fun k hk => by
      have h1 := hf.stays (by intro t; cases t <;> simp [consumed]) hn hk
      obtain ⟨g, hg⟩ := Multiset.exists_cons_of_mem h1
      exact ⟨[], by
        have := KReduction.falsumLeft (f k).relations g (f k).right x
        rwa [← hg] at this⟩
    generalize f (m' + 1) = p at hmem; generalize f m' = s at h
    cases h; simp at hmem
  · rintro ⟨n, hn⟩
    obtain ⟨m', _, h, hmem⟩ := hf.performed (t := .verumRight x) (n := n) fun k hk => by
      have h1 := hf.stays (by intro t; cases t <;> simp [consumed]) hn hk
      obtain ⟨d, hd⟩ := Multiset.exists_cons_of_mem h1
      exact ⟨[], by
        have := KReduction.verumRight (f k).relations (f k).left d x
        rwa [← hd] at this⟩
    generalize f (m' + 1) = p at hmem; generalize f m' = s at h
    cases h; simp at hmem
  · rintro a ⟨n, hn⟩
    obtain ⟨m, _, h, hmem⟩ := hf.processed (t := .negLeft x a) rfl (fun s hs => by
      obtain ⟨g, hg⟩ := Multiset.exists_cons_of_mem hs
      obtain ⟨r, _, d⟩ := s; obtain rfl := hg; exact ⟨_, .negLeft r g d x a⟩) hn
    refine ⟨m + 1, ?_⟩
    generalize f (m + 1) = p at hmem ⊢; generalize f m = s at h
    cases h; simp only [List.mem_singleton] at hmem; subst hmem; simp [Has]
  · rintro a ⟨n, hn⟩
    obtain ⟨m, _, h, hmem⟩ := hf.processed (t := .negRight x a) rfl (fun s hs => by
      obtain ⟨d, hd⟩ := Multiset.exists_cons_of_mem hs
      obtain ⟨r, g, _⟩ := s; obtain rfl := hd; exact ⟨_, .negRight r g d x a⟩) hn
    refine ⟨m + 1, ?_⟩
    generalize f (m + 1) = p at hmem ⊢; generalize f m = s at h
    cases h; simp only [List.mem_singleton] at hmem; subst hmem; simp [Has]
  · rintro a b ⟨n, hn⟩
    obtain ⟨m, _, h, hmem⟩ := hf.processed (t := .conjLeft x a b) rfl (fun s hs => by
      obtain ⟨g, hg⟩ := Multiset.exists_cons_of_mem hs
      obtain ⟨r, _, d⟩ := s; obtain rfl := hg; exact ⟨_, .conjLeft r g d x a b⟩) hn
    refine ⟨⟨m + 1, ?_⟩, ⟨m + 1, ?_⟩⟩ <;>
    · generalize f (m + 1) = p at hmem ⊢; generalize f m = s at h
      cases h; simp only [List.mem_singleton] at hmem; subst hmem; simp [Has]
  · rintro a b ⟨n, hn⟩
    obtain ⟨m, _, h, hmem⟩ := hf.processed (t := .conjRight x a b) rfl (fun s hs => by
      obtain ⟨d, hd⟩ := Multiset.exists_cons_of_mem hs
      obtain ⟨r, g, _⟩ := s; obtain rfl := hd; exact ⟨_, .conjRight r g d x a b⟩) hn
    suffices Has (f (m + 1)) (.right ⟨x, a⟩) ∨ Has (f (m + 1)) (.right ⟨x, b⟩) from
      this.imp (⟨m + 1, ·⟩) (⟨m + 1, ·⟩)
    generalize f (m + 1) = p at hmem ⊢; generalize f m = s at h
    cases h; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;> simp [Has]
  · rintro a b ⟨n, hn⟩
    obtain ⟨m, _, h, hmem⟩ := hf.processed (t := .disjLeft x a b) rfl (fun s hs => by
      obtain ⟨g, hg⟩ := Multiset.exists_cons_of_mem hs
      obtain ⟨r, _, d⟩ := s; obtain rfl := hg; exact ⟨_, .disjLeft r g d x a b⟩) hn
    suffices Has (f (m + 1)) (.left ⟨x, a⟩) ∨ Has (f (m + 1)) (.left ⟨x, b⟩) from
      this.imp (⟨m + 1, ·⟩) (⟨m + 1, ·⟩)
    generalize f (m + 1) = p at hmem ⊢; generalize f m = s at h
    cases h; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;> simp [Has]
  · rintro a b ⟨n, hn⟩
    obtain ⟨m, _, h, hmem⟩ := hf.processed (t := .disjRight x a b) rfl (fun s hs => by
      obtain ⟨d, hd⟩ := Multiset.exists_cons_of_mem hs
      obtain ⟨r, g, _⟩ := s; obtain rfl := hd; exact ⟨_, .disjRight r g d x a b⟩) hn
    refine ⟨⟨m + 1, ?_⟩, ⟨m + 1, ?_⟩⟩ <;>
    · generalize f (m + 1) = p at hmem ⊢; generalize f m = s at h
      cases h; simp only [List.mem_singleton] at hmem; subst hmem; simp [Has]
  · rintro a b ⟨n, hn⟩
    obtain ⟨m, _, h, hmem⟩ := hf.processed (t := .impLeft x a b) rfl (fun s hs => by
      obtain ⟨g, hg⟩ := Multiset.exists_cons_of_mem hs
      obtain ⟨r, _, d⟩ := s; obtain rfl := hg; exact ⟨_, .impLeft r g d x a b⟩) hn
    suffices Has (f (m + 1)) (.right ⟨x, a⟩) ∨ Has (f (m + 1)) (.left ⟨x, b⟩) from
      this.imp (⟨m + 1, ·⟩) (⟨m + 1, ·⟩)
    generalize f (m + 1) = p at hmem ⊢; generalize f m = s at h
    cases h; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;> simp [Has]
  · rintro a b ⟨n, hn⟩
    obtain ⟨m, _, h, hmem⟩ := hf.processed (t := .impRight x a b) rfl (fun s hs => by
      obtain ⟨d, hd⟩ := Multiset.exists_cons_of_mem hs
      obtain ⟨r, g, _⟩ := s; obtain rfl := hd; exact ⟨_, .impRight r g d x a b⟩) hn
    refine ⟨⟨m + 1, ?_⟩, ⟨m + 1, ?_⟩⟩ <;>
    · generalize f (m + 1) = p at hmem ⊢; generalize f m = s at h
      cases h; simp only [List.mem_singleton] at hmem; subst hmem; simp [Has]
  · rintro a b ⟨n, hn⟩
    obtain ⟨m, _, h, hmem⟩ := hf.processed (t := .iffLeft x a b) rfl (fun s hs => by
      obtain ⟨g, hg⟩ := Multiset.exists_cons_of_mem hs
      obtain ⟨r, _, d⟩ := s; obtain rfl := hg; exact ⟨_, .iffLeft r g d x a b⟩) hn
    refine ⟨⟨m + 1, ?_⟩, ⟨m + 1, ?_⟩⟩ <;>
    · generalize f (m + 1) = p at hmem ⊢; generalize f m = s at h
      cases h; simp only [List.mem_singleton] at hmem; subst hmem; simp [Has]
  · rintro a b ⟨n, hn⟩
    obtain ⟨m, _, h, hmem⟩ := hf.processed (t := .iffRight x a b) rfl (fun s hs => by
      obtain ⟨d, hd⟩ := Multiset.exists_cons_of_mem hs
      obtain ⟨r, g, _⟩ := s; obtain rfl := hd; exact ⟨_, .iffRight r g d x a b⟩) hn
    suffices (Has (f (m + 1)) (.left ⟨x, a⟩) ∧ Has (f (m + 1)) (.right ⟨x, b⟩)) ∨
        (Has (f (m + 1)) (.left ⟨x, b⟩) ∧ Has (f (m + 1)) (.right ⟨x, a⟩)) from
      this.imp (fun h => ⟨⟨m + 1, h.1⟩, ⟨m + 1, h.2⟩⟩) (fun h => ⟨⟨m + 1, h.1⟩, ⟨m + 1, h.2⟩⟩)
    generalize f (m + 1) = p at hmem ⊢; generalize f m = s at h
    cases h; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;> simp [Has]
  · rintro a ⟨n, hn⟩ y _ ⟨k, hk⟩
    obtain ⟨m, _, h, hmem⟩ := hf.performed (t := .boxLeft x y a) (n := max n k)
      fun i hi => by
        have h1 := hf.stays (by intro t; cases t <;> simp [consumed]) hn (le_of_max_le_left hi)
        have h2 := hf.stays (consumed_ne_rel _) hk (le_of_max_le_right hi)
        obtain ⟨g, hg⟩ := Multiset.exists_cons_of_mem h1
        obtain ⟨r, hr⟩ := Multiset.exists_cons_of_mem h2
        generalize f i = s at hg hr
        obtain ⟨_, _, d⟩ := s
        obtain rfl := hg; obtain rfl := hr
        exact ⟨_, .boxLeft r g d x y a⟩
    refine ⟨m + 1, ?_⟩
    generalize f (m + 1) = p at hmem ⊢; generalize f m = s at h
    cases h; simp only [List.mem_singleton] at hmem; subst hmem; simp [Has]
  · intro a hn
    obtain ⟨v, hv, h1, h2, _⟩ := hf.witnesses x trivial a hn
    exact ⟨v, hv, h1, h2⟩

end FairBranch

end HOLMS.OpenDerivations
