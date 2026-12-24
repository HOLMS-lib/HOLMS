import HOLMS.KCompleteness
import HOLMS.OpenDerivations.LoopCheck
import HOLMS.OpenDerivations.Systems
import HOLMS.TCompleteness

/-!
# Completeness for finite frames

The candidate of a leaf is always a finite frame of its logic, even when the leaf
is not finished (`Mode.candidate_mem`). Together with the normal form of
`LoopCheck`, this gives the following results for K, T, K4, S4, GL, and Grz.

* `Mode.IsCalculus.normal_form_tree`: every sequent has a finite open derivation
  whose open leaves give finite countermodels of the root. The sequent is derivable
  iff no leaf is open.
* `Mode.IsCalculus.derivable_iff`: a sequent is derivable iff it is valid in the
  finite frames of the logic, and frames of bounded size are enough.
* `K_finite`, `T_finite`, `K4_finite`, `S4_finite`, `GL_finite`, `Grz_finite`: the
  same for formulas, in the form of the theorems `*_COMPLETENESS_THM` of HOL Light.
* `K4_recorded`, `S4_recorded`: the edges recorded in a leaf of K4 form a frame of GL,
  and those in a leaf of S4 a frame of Grz. In these two logics they are not enough,
  and the candidate must add some.
* `K_axiomatic`, `T_axiomatic`: the labelled calculi for K and T prove the same
  formulas as the axiomatic ones. The other logics can be treated in the same way
  once completeness of their axiomatic calculi is available in Lean.

For GL and Grz the results on sequents require that the edges, if any, lead to
larger labels, or in Grz to the same label (`Mode.Ordered`). For GL some condition
of this kind is necessary, as the last example of `Examples` shows.

This module is a Lean-specific development. In HOL Light, completeness is proved
for the axiomatic calculi.
-/

namespace HOLMS.OpenDerivations
open HOLMS.Labelled

variable {W : Type*}

/-! ## Finite frames of the six logics -/

/-- The finite frames of the logic. -/
-- HOL: `FINITE_FRAME` (`parametric_correspondence.ml`), `RF` (`t_completeness.ml`),
-- `TF` (`k4_completeness.ml`), `RTF` (`s4_completeness.ml`), `ITF` (`gl_completeness.ml`), and
-- `RATF` (`grz_modular.ml`), respectively for K, T, K4, S4, GL, and Grz.
def Mode.finiteFrames (m : Mode) (W : Type*) : Set (Frame W) :=
  {F | F ∈ FINITE_FRAME W ∧ (m.refl → REFLEXIVE F.worlds F.rel) ∧
    (m.Trans → TRANSITIVE F.worlds F.rel) ∧
    (m.Strict → if m.refl then ANTISYMMETRIC F.worlds F.rel else IRREFLEXIVE F.worlds F.rel)}

/-- The recorded edges lead to larger labels, by any path. -/
-- HOL: no direct counterpart; `Mode.Ordered` for paths of recorded edges.
theorem Mode.Ordered.flow {m : Mode} {L : Sequent} (h : m.Ordered L) {x y}
    (hf : (supported L).Flow m x y) : x ≤ y ∧ (m.refl = false → x < y) := by
  induction hf with
  | edge he => exact h _ he
  | refl hr x => exact ⟨le_rfl, fun h => by simp [hr] at h⟩
  | trans _ _ _ ih1 ih2 => exact ⟨ih1.1.trans ih2.1, fun hr => (ih1.2 hr).trans (ih2.2 hr)⟩

/-- The candidate of a leaf is a finite frame of the logic, whether or not the leaf
is finished. In GL and Grz two labels that see each other send the same formulas;
then they are linked by recorded edges, which only lead to larger labels. -/
-- HOL: no direct counterpart; compare `ITF_MAXIMAL_CONSISTENT` (`gl_completeness.ml`).
theorem Mode.candidate_mem {m : Mode} {L : Sequent} (h : m.Strict → m.Ordered L) :
    m.candidate L ∈ m.finiteFrames Label := by
  refine ⟨(IN_FINITE_FRAME _).mpr ⟨⟨0, Nat.succ_pos _⟩, fun x y h => ⟨h.1, h.2.1⟩,
    Set.finite_lt_nat _⟩, fun hr x hx => ⟨hx, hx, (Signed.Flow.refl hr x).informed⟩,
    fun ht x y z hx _ hz h1 h2 => ⟨hx, hz, h1.2.2.trans ht h2.2.2⟩, fun hs => ?_⟩
  split
  · intro x y _ _ h1 h2
    have h3 := h1.2.2.sent_subset_sent hs.trans
    have h4 := h2.2.2.sent_subset_sent hs.trans
    exact le_antisymm ((h hs).flow (h1.2.2.2 hs (h3.antisymm h4))).1
      ((h hs).flow (h2.2.2.2 hs (h4.antisymm h3))).1
  · rename_i hr
    exact fun x _ hx => lt_irrefl x (((h hs).flow (hx.2.2.2 hs rfl)).2 (by simpa using hr))

/-- The number of worlds of the candidate. -/
-- HOL: no direct counterpart; size of the countermodel.
theorem Mode.candidate_card (m : Mode) (L : Sequent) :
    (m.candidate L).worlds.ncard = L.fresh := by
  change (Set.Iio L.fresh : Set ℕ).ncard = L.fresh
  simp [Set.ncard_eq_toFinset_card']

/-- The frame of the recorded edges of a leaf, closed as the logic requires. -/
-- HOL: no direct counterpart; the relation collected by `HOLMS_COLLECT_COUNTERMODEL`
-- (`gen_decid.ml`).
def Mode.recorded (m : Mode) (L : Sequent) : Frame Label where
  worlds := {x | x < L.fresh}
  rel x y := x < L.fresh ∧ y < L.fresh ∧ (supported L).Flow m x y

/-- The recorded edges of a leaf of K4 form a frame of GL, and those of a leaf of S4
form a frame of Grz. -/
-- HOL: no direct counterpart; frames given by a search that adds no edges.
theorem Mode.recorded_mem {m : Mode} {L : Sequent} (ht : m.Trans) (h : m.Ordered L) :
    m.recorded L ∈ (Mode.mk m.refl .strict).finiteFrames Label := by
  refine ⟨(IN_FINITE_FRAME _).mpr ⟨⟨0, Nat.succ_pos _⟩, fun x y h => ⟨h.1, h.2.1⟩,
    Set.finite_lt_nat _⟩, fun hr x hx => ⟨hx, hx, .refl (m := m) hr x⟩,
    fun _ x y z hx _ hz h1 h2 => ⟨hx, hz, .trans ht h1.2.2 h2.2.2⟩, fun _ => ?_⟩
  split
  · exact fun x y _ _ h1 h2 => le_antisymm (h.flow h1.2.2).1 (h.flow h2.2.2).1
  · rename_i hr
    exact fun x _ hx => lt_irrefl x ((h.flow hx.2.2).2 (by simpa using hr))

/-- Finite, irreflexive, transitive frames are frames of GL. -/
-- HOL: `ITF_SUBSET_TRANSNT` (`gl_completeness.ml`).
theorem GLFrame.of_finite {F : Frame W} (hF : F ∈ FINITE_FRAME W)
    (hi : IRREFLEXIVE F.worlds F.rel) (ht : TRANSITIVE F.worlds F.rel) : GLFrame F := by
  obtain ⟨_, hsub, hfin⟩ := (IN_FINITE_FRAME F).mp hF
  -- Each step is tagged with its target. A repeated tag would give a loop.
  refine ⟨ht, wellFounded_of_tags (R := F.rel) hfin (fun _ y b => b = y)
    (fun x y h => ⟨y, (hsub x y h).2, rfl⟩) ?_⟩
  rintro f hf i j _ hij rfl he
  have hw : ∀ n, f n ∈ F.worlds := fun n => (hsub _ _ (hf n)).1
  have : ∀ k, i + 1 < k → F.rel (f (i + 1)) (f k) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact hf _
    | succ k _ ih => exact ht _ _ _ (hw _) (hw _) (hw _) ih (hf k)
  exact hi _ (hw (i + 1)) (by simpa [← he] using this (j + 1) (by omega))

/-- Finite partial orders are frames of Grz. -/
-- HOL: `RATF_SUBSET_RTWN` (`grz_modular.ml`).
theorem GrzFrame.of_finite {F : Frame W} (hF : F ∈ FINITE_FRAME W)
    (hr : REFLEXIVE F.worlds F.rel) (ha : ANTISYMMETRIC F.worlds F.rel)
    (ht : TRANSITIVE F.worlds F.rel) : GrzFrame F := by
  obtain ⟨hne, hsub, hfin⟩ := (IN_FINITE_FRAME F).mp hF
  have hF' : (⟨F.worlds, fun x y => y ≠ x ∧ F.rel x y⟩ : Frame W) ∈ FINITE_FRAME W :=
    (IN_FINITE_FRAME _).mpr ⟨hne, fun x y h => hsub x y h.2, hfin⟩
  refine ⟨hr, ht, (wwf_iff_wellFounded_strict _).mpr
    (GLFrame.of_finite hF' (fun x _ h => h.1 rfl) ?_).2⟩
  intro x y z hx hy hz h1 h2
  refine ⟨fun h => h1.1 ?_, ht x y z hx hy hz h1.2 h2.2⟩
  obtain rfl := h
  exact ha y z hy hz h2.2 h1.2

/-! ## Calculi for the six logics -/

/-- `C` is a calculus for the logic `m`. It has the rules used by the search, and all
its rules are sound in the finite frames of the logic and invertible in every
model. -/
-- HOL: no direct counterpart; interface between the search and the labelled calculi.
structure Mode.IsCalculus (m : Mode) (C : Calculus) : Prop extends m.HasRules C where
  /-- Soundness in the finite frames of the logic. -/
  -- HOL: no direct counterpart; soundness clause.
  respects : ∀ F ∈ m.finiteFrames Label, ∀ V, (Signed.ofModel F V).Respects C
  /-- Invertibility in every model. -/
  -- HOL: no direct counterpart; invertibility clause.
  reflects : ∀ (F : Frame Label) V, (Signed.ofModel F V).Reflects C
  /-- The name `"open"` is reserved for open leaves. -/
  -- HOL: no direct counterpart; side condition on the names of the rules.
  no_open : ∀ args ps s, ¬C "open" args ps s

/-- Calculi with the clauses for reflexivity and transitivity, when the logic
requires them, can record the implied edges. -/
-- HOL: no direct counterpart; relational rules as Horn rules.
theorem Mode.Implies.back {m : Mode} {H : Set Horn} {C : Calculus}
    (hC : (hornCalculus H).Included C) (hr : m.refl → reflHorn ∈ H)
    (ht : m.Trans → transHorn ∈ H) {s : Sequent} {e : RelAtom} (h : m.Implies s e) :
    back C s [⟨e ::ₘ s.relations, s.left, s.right⟩] := by
  obtain ⟨x, z⟩ := e
  rcases h with ⟨h, he, _⟩ | ⟨h, y, h1, h2⟩
  · obtain rfl : x = z := he
    exact ⟨⟨"horn", []⟩, hC _ _ _ _ ⟨rfl, .intro (hr h) (fun _ => x) s.relations s.left s.right
      (by simp [reflHorn])⟩⟩
  · exact ⟨⟨"horn", []⟩, hC _ _ _ _ ⟨rfl, .intro (ht h)
      (fun n => if n = 0 then x else if n = 1 then y else z) s.relations s.left s.right
      (by simp [transHorn, rename, h1, h2])⟩⟩

/-- Calculi given by Horn clauses, for the logics without guard. -/
-- HOL: no direct counterpart; instances of `Mode.IsCalculus` without guard.
theorem Mode.isCalculus_KH {m : Mode} {H : Set Horn} (hg : m.guard = noGuard)
    (hr : m.refl → reflHorn ∈ H) (ht : m.Trans → transHorn ∈ H)
    (hH : ∀ F ∈ m.finiteFrames Label, ∀ h ∈ H, h.HoldsIn F.worlds F.rel) :
    m.IsCalculus (KH H) where
  reduce h := (hg ▸ h).back_of_noGuard
  record h := h.back (Calculus.included_union_right _ _) hr ht
  respects F hF V := Signed.respects_union.mpr
    ⟨Signed.ofModel_respects_K F V, respects_horn (hH F hF)⟩
  reflects F V := Signed.reflects_union (Signed.ofModel_reflects_K F V) (reflects_horn _ H)
  no_open := by
    rintro args ps s (h | h)
    · exact K_has_no_open args ps s h
    · exact absurd h.1 (by simp)

/-- Calculi with a guarded box-right rule. -/
-- HOL: no direct counterpart; instances of `Mode.IsCalculus` with a guard.
theorem Mode.isCalculus_KGH {m : Mode} {H : Set Horn}
    (hr : m.refl → reflHorn ∈ H) (ht : m.Trans → transHorn ∈ H)
    (hH : ∀ F ∈ m.finiteFrames Label, ∀ h ∈ H, h.HoldsIn F.worlds F.rel)
    (hG : ∀ F ∈ m.finiteFrames Label, ∀ V, (Signed.ofModel F V).Witnesses m.guard) :
    m.IsCalculus (KGH m.guard H) where
  reduce h := h.back_KGH
  record h := h.back hornCalculus_included_KGH hr ht
  respects F hF V := respects_KGH (Signed.hintikka_ofModel F V) (hG F hF V) (hH F hF)
  reflects F V := ofModel_reflects_KGH F V m.guard H
  no_open := by
    intro args ps s h
    simp [KGH, propositionalCalculus, guardCalculus, hornCalculus, Calculus.unions,
      Calculus.union, Calculus.singleton, Calculus.empty] at h

/-- The calculus for K. -/
-- HOL: no direct counterpart; instance of `Mode.IsCalculus`.
theorem isCalculus_K : modeK.IsCalculus K where
  reduce h := GuardedReduction.back_of_noGuard h
  record h := by simp [modeK, Mode.Implies, Mode.Trans] at h
  respects F _ V := Signed.ofModel_respects_K F V
  reflects F V := Signed.ofModel_reflects_K F V
  no_open := K_has_no_open

/-- The calculus for T. -/
-- HOL: no direct counterpart; instance of `Mode.IsCalculus`.
theorem isCalculus_T : modeT.IsCalculus (KH {reflHorn}) :=
  Mode.isCalculus_KH rfl (by simp) (by simp [modeT, Mode.Trans]) fun F hF => by
    simpa [horn_refl] using hF.2.1 rfl

/-- The calculus for K4. -/
-- HOL: no direct counterpart; instance of `Mode.IsCalculus`.
theorem isCalculus_K4 : modeK4.IsCalculus (KH {transHorn}) :=
  Mode.isCalculus_KH rfl (by simp [modeK4]) (by simp) fun F hF => by
    simpa [horn_trans] using hF.2.2.1 (by simp [modeK4, Mode.Trans])

/-- The calculus for S4. -/
-- HOL: no direct counterpart; instance of `Mode.IsCalculus`.
theorem isCalculus_S4 : modeS4.IsCalculus (KH {reflHorn, transHorn}) :=
  Mode.isCalculus_KH rfl (by simp) (by simp) fun F hF => by
    simpa [horn_refl, horn_trans] using ⟨hF.2.1 rfl, hF.2.2.1 (by simp [modeS4, Mode.Trans])⟩

/-- The calculus for GL. -/
-- HOL: no direct counterpart; instance of `Mode.IsCalculus`.
theorem isCalculus_GL : modeGL.IsCalculus calcGL := by
  have key : ∀ F ∈ modeGL.finiteFrames Label, GLFrame F := fun F hF =>
    .of_finite hF.1 (by simpa [modeGL] using hF.2.2.2 rfl)
      (hF.2.2.1 (by simp [modeGL, Mode.Trans]))
  exact Mode.isCalculus_KGH (m := modeGL) (by simp [modeGL]) (by simp)
    (fun F hF => (key F hF).holdsIn) fun F hF V => (key F hF).witnesses V

/-- The calculus for Grz. -/
-- HOL: no direct counterpart; instance of `Mode.IsCalculus`.
theorem isCalculus_Grz : modeGrz.IsCalculus calcGrz := by
  have key : ∀ F ∈ modeGrz.finiteFrames Label, GrzFrame F := fun F hF =>
    .of_finite hF.1 (hF.2.1 rfl) (by simpa [modeGrz] using hF.2.2.2 rfl)
      (hF.2.2.1 (by simp [modeGrz, Mode.Trans]))
  exact Mode.isCalculus_KGH (m := modeGrz) (by simp) (by simp)
    (fun F hF => (key F hF).holdsIn) fun F hF V => (key F hF).witnesses V

/-! ## Normal form and completeness -/

namespace Mode.IsCalculus
variable {m : Mode} {C : Calculus}

/-- The normal form as a raw proof tree. Each open leaf gives a countermodel of the
root in a finite frame of the logic, of bounded size, and there are no open leaves
iff the sequent is derivable. -/
-- HOL: no direct counterpart; finite normal form for the six logics.
theorem normal_form_tree (hC : m.IsCalculus C) (s : Sequent) (hs : m.Strict → m.Ordered s) :
    ∃ t, Labelled.Valid (withOpen C) t ∧ t.conclusion = s ∧
      (∀ L ∈ openLeaves t, m.candidate L ∈ m.finiteFrames Label ∧
        (m.candidate L).worlds.ncard ≤ m.bound s ∧ m.SelfRefuting L ∧
        s.Counterexample (m.candidate L) (candidateVal L) (anchor L)) ∧
      (openLeaves t = [] ↔ Derivable C s) := by
  obtain ⟨t, ht, rfl, hU⟩ := exists_tree_of_cover (hC.normal_form s)
  have hU := hU hC.no_open
  have hmem : ∀ L ∈ openLeaves t, m.candidate L ∈ m.finiteFrames Label := fun L hL =>
    candidate_mem fun h => (hU L hL).2.1 (hs h)
  have hroot : ∀ L ∈ openLeaves t,
      t.conclusion.Counterexample (m.candidate L) (candidateVal L) (anchor L) := fun L hL =>
    (Signed.realizes_ofModel.mp (model_reading (hC.reflects _ _) ht hL
      (Signed.realizes_ofModel.mpr ⟨anchor_respects m L, (hU L hL).1⟩))).2
  refine ⟨t, ht, rfl, fun L hL => ⟨hmem L hL,
    (m.candidate_card L).trans_le (hU L hL).2.2, (hU L hL).1, hroot L hL⟩,
    fun h => ⟨t, valid_of_closed ht h, rfl⟩, fun hd => ?_⟩
  refine List.eq_nil_iff_forall_not_mem.mpr fun L hL => ?_
  exact (hC.respects _ (hmem L hL) _).not_derivable
    (Signed.realizes_ofModel.mpr ⟨anchor_respects m L, hroot L hL⟩) hd

/-- Soundness and completeness for the finite frames of the logic. Frames of bounded
size are enough for completeness. -/
-- HOL: no direct counterpart; sequent form of `Mode.IsCalculus.derivable_goal_iff`.
theorem derivable_iff (hC : m.IsCalculus C) {s : Sequent} (hs : m.Strict → m.Ordered s) :
    Derivable C s ↔
      ∀ F ∈ m.finiteFrames Label, F.worlds.ncard ≤ m.bound s → s.ValidOn F := by
  constructor
  · intro hd F hF _ V ρ hρ hc
    exact (hC.respects F hF V).not_derivable (Signed.realizes_ofModel.mpr ⟨hρ, hc⟩) hd
  · intro hv
    obtain ⟨t, _, _, hL, hiff⟩ := hC.normal_form_tree s hs
    refine hiff.mp (List.eq_nil_iff_forall_not_mem.mpr fun L h => ?_)
    obtain ⟨h1, h2, _, h4⟩ := hL L h
    exact hv _ h1 h2 _ _ (anchor_respects m L) h4

/-- Soundness and completeness for formulas. -/
-- HOL: labelled analogue of the theorems `*_COMPLETENESS_THM` for the six logics.
theorem derivable_goal_iff (hC : m.IsCalculus C) (A : Form) :
    Derivable C (goal A) ↔ A.Valid (m.finiteFrames Label) := by
  constructor
  · exact fun hd F hF => validOn_goal.mp fun V ρ hρ hc =>
      (hC.respects F hF V).not_derivable (Signed.realizes_ofModel.mpr ⟨hρ, hc⟩) hd
  · exact fun hv => (hC.derivable_iff fun _ e he => by simp [goal] at he).mpr
      fun F hF _ => validOn_goal.mpr (hv F hF)

end Mode.IsCalculus

/-! ## The six logics -/

/-- K and finite frames. -/
-- HOL: labelled analogue of `K_COMPLETENESS_THM` (`k_completeness.ml`).
theorem K_finite (A : Form) : Derivable K (goal A) ↔ A.Valid (FINITE_FRAME Label) := by
  rw [isCalculus_K.derivable_goal_iff]
  simp [Form.Valid, Mode.finiteFrames, modeK, Mode.Trans, Mode.Strict]

/-- T and finite reflexive frames. -/
-- HOL: labelled analogue of `T_COMPLETENESS_THM` (`t_completeness.ml`).
theorem T_finite (A : Form) : Derivable (KH {reflHorn}) (goal A) ↔ A.Valid (RF Label) := by
  rw [isCalculus_T.derivable_goal_iff]
  simp [Form.Valid, RF, Mode.finiteFrames, modeT, Mode.Trans, Mode.Strict]

/-- K4 and finite transitive frames. -/
-- HOL: labelled analogue of `K4_COMPLETENESS_THM` (`k4_completeness.ml`).
theorem K4_finite (A : Form) : Derivable (KH {transHorn}) (goal A) ↔
    A.Valid {F : Frame Label | F ∈ FINITE_FRAME Label ∧ TRANSITIVE F.worlds F.rel} := by
  rw [isCalculus_K4.derivable_goal_iff]
  simp [Form.Valid, Mode.finiteFrames, modeK4, Mode.Trans, Mode.Strict]

/-- S4 and finite, reflexive, transitive frames. -/
-- HOL: labelled analogue of `S4_COMPLETENESS_THM` (`s4_completeness.ml`).
theorem S4_finite (A : Form) : Derivable (KH {reflHorn, transHorn}) (goal A) ↔
    A.Valid {F : Frame Label | F ∈ FINITE_FRAME Label ∧ REFLEXIVE F.worlds F.rel ∧
      TRANSITIVE F.worlds F.rel} := by
  rw [isCalculus_S4.derivable_goal_iff]
  simp [Form.Valid, Mode.finiteFrames, modeS4, Mode.Trans, Mode.Strict]

/-- GL and finite, irreflexive, transitive frames. -/
-- HOL: labelled analogue of `GL_COMPLETENESS_THM` (`gl_completeness.ml`).
theorem GL_finite (A : Form) : Derivable calcGL (goal A) ↔
    A.Valid {F : Frame Label | F ∈ FINITE_FRAME Label ∧ IRREFLEXIVE F.worlds F.rel ∧
      TRANSITIVE F.worlds F.rel} := by
  rw [isCalculus_GL.derivable_goal_iff]
  simp [Form.Valid, Mode.finiteFrames, modeGL, Mode.Trans, Mode.Strict, and_comm]

/-- Grz and finite partial orders. -/
-- HOL: labelled analogue of `S4GRZ_COMPLETENESS_THM` (`grz_modular.ml`).
theorem Grz_finite (A : Form) : Derivable calcGrz (goal A) ↔
    A.Valid {F : Frame Label | F ∈ FINITE_FRAME Label ∧ REFLEXIVE F.worlds F.rel ∧
      ANTISYMMETRIC F.worlds F.rel ∧ TRANSITIVE F.worlds F.rel} := by
  rw [isCalculus_Grz.derivable_goal_iff]
  simp [Form.Valid, Mode.finiteFrames, modeGrz, Mode.Trans, Mode.Strict, and_comm]

/-! ## Recorded edges are not enough for K4 and S4 -/

/-- In K4 the recorded edges alone refute no formula derivable in GL. To refute those
that are not derivable in K4, some edge must be added. -/
-- HOL: no direct counterpart; limit of a search in K4 that adds no edges.
theorem K4_recorded {A : Form} (hA : Derivable calcGL (goal A)) {L : Sequent}
    (hL : modeK4.Ordered L) : A.holdsIn (modeK4.recorded L) :=
  (isCalculus_GL.derivable_goal_iff A).mp hA _
    (Mode.recorded_mem (by simp [modeK4, Mode.Trans]) hL)

/-- In S4 the recorded edges alone refute no formula derivable in Grz. To refute those
that are not derivable in S4, some edge must be added. -/
-- HOL: no direct counterpart; limit of a search in S4 that adds no edges.
theorem S4_recorded {A : Form} (hA : Derivable calcGrz (goal A)) {L : Sequent}
    (hL : modeS4.Ordered L) : A.holdsIn (modeS4.recorded L) :=
  (isCalculus_Grz.derivable_goal_iff A).mp hA _
    (Mode.recorded_mem (by simp [modeS4, Mode.Trans]) hL)

/-! ## The axiomatic calculi -/

/-- The labelled calculus for K proves the same formulas as the axiomatic one. -/
-- HOL: no direct counterpart; composes `K_finite` with `K_FINITE_FRAME_VALID` and
-- `K_COMPLETENESS_THM_GEN` (`k_completeness.ml`).
theorem K_axiomatic (A : Form) : Derivable K (goal A) ↔ ModProves ∅ ∅ A :=
  (K_finite A).trans ⟨K_COMPLETENESS_THM_GEN, K_FINITE_FRAME_VALID⟩

/-- The labelled calculus for T proves the same formulas as the axiomatic one. -/
-- HOL: no direct counterpart; composes `T_finite` with `T_RF_VALID` and
-- `T_COMPLETENESS_THM_GEN` (`t_completeness.ml`).
theorem T_axiomatic (A : Form) : Derivable (KH {reflHorn}) (goal A) ↔ ModProves T_AX ∅ A :=
  (T_finite A).trans ⟨T_COMPLETENESS_THM_GEN, T_RF_VALID⟩

end HOLMS.OpenDerivations
