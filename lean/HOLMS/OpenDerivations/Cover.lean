import Mathlib.Data.Set.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Basic.Countable.Defs

/-!
# Open derivations and refutations, abstractly

The part of the theory that does not mention modal logic. A rule system is any
relation `R : S → List S → Prop`, where `R s ps` says that some rule, read
backwards, reduces the goal `s` to the premises `ps`.

* `Cover R U s` (least fixed point): `s` has a finite open derivation with all
  its open leaves in `U`. In particular `Cover R ∅ s` is derivability.
* `Pos R F s` (greatest fixed point): `s` can be refuted without leaving `F`.
* `Cover.run` lets the two interact, and `not_cover_iff_pos` says that they are
  complementary.
* `generic_branch` builds the infinite branches used in completeness proofs.
* `OpenDer.two_readings` is the abstract form of the main theorem: a model
  refutes the root of an open derivation iff it refutes one of its open leaves.

This module is a Lean-specific development with no direct counterpart in HOL
Light.
-/

namespace HOLMS.OpenDerivations

universe u v
variable {S : Type u} (R : S → List S → Prop)

/-- The goal `s` has a finite open derivation whose open leaves all lie in `U`.
With `U = ∅` this is derivability. -/
-- HOL: no direct counterpart; least fixed point of a rule system.
inductive Cover (U : Set S) : S → Prop
  -- The goal is left open.
  -- HOL: no direct counterpart; open leaf.
  | hole {s} (h : s ∈ U) : Cover U s
  -- A rule reduces the goal to premises that are all covered.
  -- HOL: no direct counterpart; rule application.
  | step {s ps} (h : R s ps) (kids : ∀ p ∈ ps, Cover U p) : Cover U s

/-- A set of goals from which no rule can escape: whatever rule is applied to a
member, some premise is again a member. -/
-- HOL: no direct counterpart; goals that resist every rule; ingredient of `Pos`.
def Stable (X : Set S) : Prop :=
  ∀ s ∈ X, ∀ ps, R s ps → ∃ p ∈ ps, p ∈ X

/-- The goal `s` belongs to a stable set contained in `F`. This is the greatest
fixed point dual to `Cover`. -/
-- HOL: no direct counterpart; greatest fixed point dual to `Cover`; abstract refutations.
def Pos (F : Set S) (s : S) : Prop :=
  ∃ X : Set S, s ∈ X ∧ X ⊆ F ∧ Stable R X

variable {R}

/-- Open derivations can be grafted onto the open leaves of another one. -/
-- HOL: no direct counterpart; composition of open derivations, used by `generic_branch`.
theorem Cover.graft {U V : Set S} {s : S} (h : Cover R U s)
    (hUV : ∀ u ∈ U, Cover R V u) : Cover R V s := by
  induction h with
  | hole h => exact hUV _ h
  | step h _ ih => exact .step h ih

/-- An open derivation played against a refutation of its root ends in an open
leaf that is still refuted. -/
-- HOL: no direct counterpart; interaction of an open derivation with a refutation of its root.
theorem Cover.run {U X : Set S} {s : S} (h : Cover R U s)
    (hX : Stable R X) (hs : s ∈ X) : ∃ u ∈ U, u ∈ X := by
  induction h with
  | hole h => exact ⟨_, h, hs⟩
  | step h _ ih =>
      obtain ⟨p, hp, hpX⟩ := hX _ hs _ h
      exact ih p hp hpX

/-- `Cover.run` in terms of `Pos`: the compatibility rule of formal topology. -/
-- HOL: no direct counterpart; compatibility of `Cover` with `Pos`.
theorem Cover.compat {U F : Set S} {s : S} (h : Cover R U s) (hp : Pos R F s) :
    ∃ u ∈ U, Pos R F u := by
  obtain ⟨X, hs, hXF, hX⟩ := hp
  obtain ⟨u, hu, huX⟩ := h.run hX hs
  exact ⟨u, hu, X, huX, hXF, hX⟩

/-- Classically, a goal has no open derivation with leaves in `U` iff it can be
refuted while avoiding `U`. -/
-- HOL: no direct counterpart; duality of the two fixed points.
theorem not_cover_iff_pos {U : Set S} {s : S} : ¬Cover R U s ↔ Pos R Uᶜ s := by
  constructor
  · intro h
    refine ⟨{t | ¬Cover R U t}, h, fun t ht hu => ht (.hole hu), ?_⟩
    intro t ht ps hps
    by_contra hnone
    push Not at hnone
    exact ht (.step hps fun p hp => not_not.mp (hnone p hp))
  · intro h hc
    obtain ⟨u, hu, X, huX, hXU, _⟩ := hc.compat h
    exact hXU huX hu

/-- Underivability is a coinductive notion. -/
-- HOL: no direct counterpart; duality for derivations without open leaves.
theorem not_derivable_iff_pos {s : S} : ¬Cover R ∅ s ↔ Pos R Set.univ s := by
  rw [not_cover_iff_pos, Set.compl_empty]

/-- Generic branches, in the style of the Rasiowa-Sikorski lemma. If every task
`D n` can be carried out on every goal by a finite open derivation, then every
underivable goal starts an infinite branch that carries out all the tasks and
never becomes derivable. -/
-- HOL: no direct counterpart; abstract source of the infinite branches used for completeness.
theorem generic_branch (D : ℕ → S → Set S) (hD : ∀ n s, Cover R (D n s) s)
    {s : S} (hs : ¬Cover R ∅ s) :
    ∃ f : ℕ → S, f 0 = s ∧ (∀ n, ¬Cover R ∅ (f n)) ∧ ∀ n, f (n + 1) ∈ D n (f n) := by
  classical
  have next : ∀ n (t : {t : S // ¬Cover R ∅ t}),
      ∃ t' : {t : S // ¬Cover R ∅ t}, t'.1 ∈ D n t.1 := by
    intro n t
    by_contra hnone
    push Not at hnone
    refine t.2 ((hD n t.1).graft fun u hu => ?_)
    by_contra hu'
    exact hnone ⟨u, hu'⟩ hu
  choose g hg using next
  let f : ℕ → {t : S // ¬Cover R ∅ t} := fun n => Nat.rec ⟨s, hs⟩ (fun n t => g n t) n
  exact ⟨fun n => (f n).1, rfl, fun n => (f n).2, fun n => hg n (f n)⟩

/-- An enumeration that visits every task infinitely often. It replaces the
explicit agenda usually found in completeness proofs. -/
-- HOL: no direct counterpart; scheduling of the tasks along an infinite branch.
theorem exists_fair (T : Type v) [Countable T] [Nonempty T] :
    ∃ e : ℕ → T, ∀ t m, ∃ n, m ≤ n ∧ e n = t := by
  obtain ⟨g, hg⟩ := exists_surjective_nat T
  refine ⟨fun n => g n.unpair.1, fun t m => ?_⟩
  obtain ⟨k, rfl⟩ := hg t
  exact ⟨Nat.pair k m, Nat.right_le_pair k m, by simp⟩

/-!
## The two readings

`Ref m s` says that the model `m` refutes the goal `s`. Soundness and
invertibility of the rules are two independent hypotheses, one for each
direction of `OpenDer.two_readings`.
-/

variable (R) in
/-- A model refuting the conclusion of a rule refutes one of its premises. -/
-- HOL: no direct counterpart; abstract soundness of the rules in a model.
def SoundFor {M : Type v} (Ref : M → S → Prop) : Prop :=
  ∀ m s ps, R s ps → Ref m s → ∃ p ∈ ps, Ref m p

variable (R) in
/-- A model refuting a premise of a rule refutes its conclusion. -/
-- HOL: no direct counterpart; abstract invertibility of the rules in a model.
def InvertibleFor {M : Type v} (Ref : M → S → Prop) : Prop :=
  ∀ m s ps, R s ps → ∀ p ∈ ps, Ref m p → Ref m s

/-- Soundness says exactly that the goals refuted by any model form a stable set. -/
-- HOL: no direct counterpart; relates abstract soundness to `Stable`.
theorem soundFor_iff_stable {M : Type v} (Ref : M → S → Prop) :
    SoundFor R Ref ↔ ∀ m, Stable R {s | Ref m s} :=
  ⟨fun h m s hs ps hps => h m s ps hps hs, fun h m s ps hps hs => h m s hs ps hps⟩

variable (R) in
/-- `OpenDer R s L`: an open derivation of `s` whose set of open leaves is
exactly `L`, while `Cover` only bounds that set. -/
-- HOL: no direct counterpart; open derivations with the exact set of their open leaves.
inductive OpenDer : S → Set S → Prop
  -- The goal is left open.
  -- HOL: no direct counterpart; derivation that leaves its root open.
  | hole (s) : OpenDer s {s}
  -- The open leaves of a rule application are those of its premises.
  -- HOL: no direct counterpart; rule application, collecting the open leaves of the premises.
  | step {s ps} (L : S → Set S) (h : R s ps) (kids : ∀ p ∈ ps, OpenDer p (L p)) :
      OpenDer s {u | ∃ p ∈ ps, u ∈ L p}

/-- The two readings of an open derivation, abstractly. Whether the derivation
is closed, saturated, or half finished, the models refuting its root are
exactly those refuting one of its open leaves. -/
-- HOL: no direct counterpart; abstract form of the main theorem of this development.
theorem OpenDer.two_readings {M : Type v} {Ref : M → S → Prop}
    (hs : SoundFor R Ref) (hi : InvertibleFor R Ref) {s : S} {L : Set S}
    (d : OpenDer R s L) (m : M) : Ref m s ↔ ∃ u ∈ L, Ref m u := by
  induction d with
  | hole s => simp
  | @step s ps L h _ ih =>
      constructor
      · intro hm
        obtain ⟨p, hp, hpm⟩ := hs m s ps h hm
        obtain ⟨u, hu, hum⟩ := (ih p hp).mp hpm
        exact ⟨u, ⟨p, hp, hu⟩, hum⟩
      · rintro ⟨u, ⟨p, hp, hu⟩, hum⟩
        exact hi m s ps h p hp ((ih p hp).mpr ⟨u, hu, hum⟩)

end HOLMS.OpenDerivations
