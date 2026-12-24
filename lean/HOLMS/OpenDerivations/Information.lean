import HOLMS.OpenDerivations.GL
import HOLMS.OpenDerivations.Grz

/-!
# A relation computed from what worlds know

`Interval` describes the relations that turn a saturated structure into a
countermodel, but does not choose one. This module chooses one, by a single
formula that serves six logics.

| Frames        | no condition | transitive | transitive, no infinite chain |
| ------------- | ------------ | ---------- | ----------------------------- |
| any           | K            | K4         | GL                            |
| reflexive     | T            | S4         | Grz                           |

The formula compares what worlds know.

* A world has *received* `a` if the recorded edges lead to it from a world with a
  true `□a` (`Signed.received`).
* A world *sends* what a new successor would receive from it (`Signed.sent`): the
  scopes of its true boxes and, in the transitive logics, all that it has
  received.

By `Signed.Informed`, `x` sees `y` iff `y` has received all that `x` sends. In GL
and Grz, if `x` and `y` send the same formulas, knowledge alone cannot tell which
of the two comes first; then the recorded edges must lead from `x` to `y`.

Recorded edges always satisfy this condition (`Flow.informed`), so the new
relation only adds edges to them. `Local.informed` shows that it lies in the
interval, provided that whatever has been received is true and that every false
box has a witness. The witness need not be a recorded successor: it is enough
that it has received all that the world with the false box sends. This is what
makes a loop check possible; see `Finished` and `LoopCheck`.

This module is a Lean-specific development. The standard relations used in the
completeness proofs of HOL Light compare maximal consistent lists in a similar
way; see the note on `Signed.Informed`.
-/

namespace HOLMS.OpenDerivations

variable {W : Type*}

/-! ## Six logics -/

/-- What the frames of a logic satisfy, apart from reflexivity. -/
-- HOL: no direct counterpart; columns of the table of logics.
inductive Shape
  -- No condition: K and T.
  -- HOL: no direct counterpart; column of K and T.
  | plain
  -- Transitivity: K4 and S4.
  -- HOL: no direct counterpart; column of K4 and S4.
  | transitive
  -- Transitivity, and no infinite chain of distinct worlds: GL and Grz.
  -- HOL: no direct counterpart; column of GL and Grz.
  | strict

/-- One of the six logics K, T, K4, S4, GL, and Grz. -/
-- HOL: no direct counterpart; index of the six logics treated uniformly.
structure Mode where
  /-- Whether the frames of the logic are reflexive. -/
  -- HOL: no direct counterpart; row of the table of logics.
  refl : Bool
  /-- What else the frames of the logic satisfy. -/
  -- HOL: no direct counterpart; column of the table of logics.
  shape : Shape

/-- The mode of K. -/
-- HOL: no direct counterpart; index of the logic without axiom schemas.
def modeK : Mode := ⟨false, .plain⟩

/-- The mode of T. -/
-- HOL: no direct counterpart; index of the logic of `T_AX` (`t_completeness.ml`).
def modeT : Mode := ⟨true, .plain⟩

/-- The mode of K4. -/
-- HOL: no direct counterpart; index of the logic of `K4_AX` (`k4_completeness.ml`).
def modeK4 : Mode := ⟨false, .transitive⟩

/-- The mode of S4. -/
-- HOL: no direct counterpart; index of the logic of `S4_AX` (`s4_completeness.ml`).
def modeS4 : Mode := ⟨true, .transitive⟩

/-- The mode of GL. -/
-- HOL: no direct counterpart; index of the logic of `GL_AX` (`gl_completeness.ml`).
def modeGL : Mode := ⟨false, .strict⟩

/-- The mode of Grz. -/
-- HOL: no direct counterpart; index of the logic of `S4GRZ_AX` (`grz_boolos.ml`).
def modeGrz : Mode := ⟨true, .strict⟩

namespace Mode

/-- The frames of the logic are transitive. -/
-- HOL: no direct counterpart; excludes K and T.
def Trans (m : Mode) : Prop := m.shape ≠ .plain

/-- The logic is GL or Grz. -/
-- HOL: no direct counterpart; selects GL and Grz.
def Strict (m : Mode) : Prop := m.shape = .strict

/-- The frames of GL and Grz are transitive. -/
-- HOL: no direct counterpart; relates the two conditions on modes.
theorem Strict.trans {m : Mode} (h : m.Strict) : m.Trans := by
  unfold Trans; rw [h]; simp

/-- The guard of the box-right rule of the logic. -/
-- HOL: no direct counterpart; guards of the six logics.
def guard (m : Mode) : Guard :=
  match m.shape, m.refl with
  | .strict, false => loeb
  | .strict, true => grz
  | _, _ => noGuard

end Mode

/-! ## What a world receives and what it sends -/

namespace Signed

/-- The recorded edges lead from `x` to `y`, by the frame conditions of the logic. -/
-- HOL: no direct counterpart; closure of a relation under the conditions of a mode.
inductive Flow (X : Signed W) (m : Mode) : W → W → Prop
  -- Along a single edge.
  -- HOL: no direct counterpart; recorded edge.
  | edge {x y} (h : X.rel x y) : Flow X m x y
  -- By reflexivity.
  -- HOL: no direct counterpart; closure under reflexivity.
  | refl (h : m.refl) (x) : Flow X m x x
  -- By transitivity.
  -- HOL: no direct counterpart; closure under transitivity.
  | trans (h : m.Trans) {x y z} (h1 : Flow X m x y) (h2 : Flow X m y z) : Flow X m x z

/-- The scopes of the true boxes from which the recorded edges lead to `y`. -/
-- HOL: no direct counterpart; formulas transmitted to a world.
def received (X : Signed W) (m : Mode) (y : W) : Set Form :=
  {b | ∃ w, X.Flow m w y ∧ X.pos (.box b) w}

/-- What a new successor of `x` would receive: the scopes of the true boxes of `x`
and, in the transitive logics, all that `x` has received. -/
-- HOL: no direct counterpart; formulas transmitted by a world.
def sent (X : Signed W) (m : Mode) (x : W) : Set Form :=
  {b | ∃ w, (w = x ∨ m.Trans ∧ X.Flow m w x) ∧ X.pos (.box b) w}

/-- The relation computed from what worlds know: `y` has received all that `x`
sends. In GL and Grz, if both send the same formulas, the recorded edges must
also lead from `x` to `y`. -/
-- HOL: no direct counterpart; compare `K4_STANDARD_REL` (`k4_completeness.ml`),
-- `GL_STANDARD_REL` (`gl_completeness.ml`), and `S4GRZ_STANDARD_REL` (`grz_boolos.ml`).
def Informed (X : Signed W) (m : Mode) (x y : W) : Prop :=
  X.sent m x ⊆ X.received m y ∧ (m.Strict → X.sent m x = X.sent m y → X.Flow m x y)

variable {X : Signed W} {m : Mode} {x y z : W}

/-- A world sends the scopes of its own true boxes. -/
-- HOL: no direct counterpart; first clause of `Signed.sent`.
theorem box_mem_sent {b : Form} (h : X.pos (.box b) x) : b ∈ X.sent m x := ⟨x, .inl rfl, h⟩

/-- In the transitive logics a world sends all that it has received. -/
-- HOL: no direct counterpart; second clause of `Signed.sent`.
theorem received_subset_sent (h : m.Trans) : X.received m y ⊆ X.sent m y :=
  fun _ ⟨w, hw, hb⟩ => ⟨w, .inr ⟨h, hw⟩, hb⟩

/-- In the reflexive logics a world receives all that it sends. -/
-- HOL: no direct counterpart; transmission along a loop.
theorem sent_subset_received_self (h : m.refl) : X.sent m y ⊆ X.received m y := by
  rintro b ⟨w, rfl | ⟨_, hw⟩, hb⟩
  · exact ⟨w, .refl h w, hb⟩
  · exact ⟨w, hw, hb⟩

/-- What a world sends arrives wherever the recorded edges lead. -/
-- HOL: no direct counterpart; transmission along recorded edges.
theorem Flow.sent_subset (h : X.Flow m x y) : X.sent m x ⊆ X.received m y := by
  rintro b ⟨w, rfl | ⟨ht, hw⟩, hb⟩
  · exact ⟨w, h, hb⟩
  · exact ⟨w, .trans ht hw h, hb⟩

/-- No recorded edge is lost. -/
-- HOL: no direct counterpart; the computed relation extends the recorded one.
theorem Flow.informed (h : X.Flow m x y) : X.Informed m x y := ⟨h.sent_subset, fun _ _ => h⟩

/-- In the transitive logics, whoever `x` sees sends at least what `x` sends. -/
-- HOL: no direct counterpart; monotonicity of `Signed.sent` along the computed relation.
theorem Informed.sent_subset_sent (ht : m.Trans) (h : X.Informed m x y) :
    X.sent m x ⊆ X.sent m y := h.1.trans (received_subset_sent ht)

/-- The computed relation is transitive in the transitive logics. -/
-- HOL: no direct counterpart; compare `TRANSITIVE` in the frames of the standard relations.
theorem Informed.trans (ht : m.Trans) (h1 : X.Informed m x y) (h2 : X.Informed m y z) :
    X.Informed m x z := by
  have hxy := h1.sent_subset_sent ht
  have hyz := h2.sent_subset_sent ht
  refine ⟨hxy.trans h2.1, fun hs he => ?_⟩
  have e1 : X.sent m x = X.sent m y := hxy.antisymm (hyz.trans he.ge)
  exact .trans ht (h1.2 hs e1) (h2.2 hs (e1.symm.trans he))

/-! ## The computed relation lies in the interval -/

/-- The computed relation gives a Hintikka structure, provided that whatever has
been received is true, and that every false `□a` at `x` has a witness `y`. Either
the recorded edges lead from `x` to `y`, or `y` has received all that `x` sends and
knows the guard. -/
-- HOL: no direct counterpart; choice of a relation in the interval of models, for six logics.
theorem Local.informed (h : X.Local)
    (hrec : ∀ y ∈ X.worlds, ∀ b ∈ X.received m y, X.pos b y)
    (hwit : ∀ x ∈ X.worlds, ∀ a, X.neg (.box a) x → ∃ y ∈ X.worlds, X.neg a y ∧
      (X.Flow m x y ∨ (X.sent m x ⊆ X.received m y ∧
        ∀ c, Form.box c ∈ m.guard a → c ∈ X.sent m y))) :
    (X.withRel (X.Informed m)).Hintikka := by
  -- Without the condition for GL and Grz the relation is clearly in the interval.
  have h0 : (X.withRel fun x y => X.sent m x ⊆ X.received m y).Hintikka := by
    refine (h.interval _).mpr ⟨fun x _ y hy hxy a ha => hrec y hy a (hxy (box_mem_sent ha)),
      fun x hx a ha => ?_⟩
    obtain ⟨y, hy, hay, hf | ⟨hs, _⟩⟩ := hwit x hx a ha
    · exact ⟨y, hy, hf.sent_subset, hay⟩
    · exact ⟨y, hy, hs, hay⟩
  -- Hence the marks are coherent, and it remains to see that the witnesses survive.
  have hcoh : ∀ {A w}, w ∈ X.worlds → X.pos A w → X.neg A w → False :=
    fun hw h1 h2 => h0.consistent hw h1 h2
  refine h0.shrink (fun x y hxy => hxy.1) fun x hx a ha => ?_
  obtain ⟨y, hy, hay, hf | ⟨hs, hguard⟩⟩ := hwit x hx a ha
  · exact ⟨y, hy, hf.informed, hay⟩
  by_cases hst : m.Strict ∧ X.sent m x = X.sent m y
  · -- If `x` sends what `y` sends, then `x` too knows the guard.
    obtain ⟨hst, heq⟩ := hst
    obtain ⟨_ | _, sh⟩ := m
    · -- In GL this is impossible, since `a` would be true at `y`.
      obtain rfl : sh = .strict := hst
      have : a ∈ X.sent ⟨false, .strict⟩ y := hguard a (by simp [Mode.guard, loeb])
      exact (hcoh hy (hrec y hy a (hs (heq ▸ this))) hay).elim
    · -- In Grz it follows that `a` is false at `x`, which is its own witness.
      obtain rfl : sh = .strict := hst
      have : (.imp a (.box a)) ∈ X.sent ⟨true, .strict⟩ y :=
        hguard _ (by simp [Mode.guard, grz])
      have := hrec x hx _ (sent_subset_received_self rfl (heq ▸ this))
      rcases h.imp_pos x hx _ _ this with hax | hbox
      · exact ⟨x, hx, (Flow.refl rfl x).informed, hax⟩
      · exact (hcoh hx hbox ha).elim
  · exact ⟨y, hy, ⟨hs, fun h1 h2 => (hst ⟨h1, h2⟩).elim⟩, hay⟩

end Signed

end HOLMS.OpenDerivations
