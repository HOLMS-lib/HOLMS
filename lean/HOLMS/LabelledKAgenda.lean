import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Set.Basic

/-!
# A fair FIFO agenda for labelled K saturation

This scratch module isolates the scheduling fact needed by a fair saturation
construction. At every transition the current head is discarded and a finite
batch of new tasks is appended at the tail. Consequently no later batch can
overtake a task that is already in the queue.

The result is deliberately independent of the concrete labelled-calculus task
type. In particular, finiteness of the type of all possible tasks is not
needed: every queue and every newly appended batch is a finite `List`.
-/

namespace HOLMS.Labelled.KAgenda

universe u

variable {Task : Type u}

/-- The task selected at the next transition, if the agenda is nonempty. -/
def selected (agenda : List Task) : Option Task := agenda.head?

/-- Discard the current head and append all newly generated tasks at the tail. -/
def advance (agenda added : List Task) : List Task := agenda.tail ++ added

/-- Agenda after `n` transitions. `added n` is appended by transition `n`. -/
def run (initial : List Task) (added : Nat → List Task) : Nat → List Task
  | 0 => initial
  | n + 1 => advance (run initial added n) (added n)

/-- Restarting after the first transition is the same as shifting the stream
of appended batches by one. -/
theorem run_succ_shift (initial : List Task) (added : Nat → List Task) (n : Nat) :
    run initial added (n + 1) =
      run (advance initial (added 0)) (fun k => added (k + 1)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change advance (run initial added (n + 1)) (added (n + 1)) =
        advance
          (run (advance initial (added 0)) (fun k => added (k + 1)) n)
          (added (n + 1))
      rw [ih]

/-- Splitting a run after `m` transitions and restarting with the appropriately
shifted stream of batches does not change the resulting agenda. -/
theorem run_add (initial : List Task) (added : Nat → List Task) (m n : Nat) :
    run initial added (m + n) =
      run (run initial added m) (fun k => added (m + k)) n := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
      change advance (run initial added (m + n)) (added (m + n)) =
        advance
          (run (run initial added m) (fun k => added (m + k)) n)
          (added (m + n))
      rw [ih]

/-- An element at a known position in the current FIFO queue is selected after
exactly the length of the prefix before it. Tasks appended in the meantime
cannot overtake it. -/
theorem selected_after_prefix (front suffix : List Task) (task : Task)
    (added : Nat → List Task) :
    selected (run (front ++ task :: suffix) added front.length) = some task := by
  induction front generalizing suffix added with
  | nil => simp [run, selected]
  | cons first front ih =>
      rw [List.length_cons, run_succ_shift]
      simpa [advance, List.append_assoc] using
        (ih (suffix := suffix ++ added 0) (added := fun k => added (k + 1)))

private theorem eq_append_cons_of_mem {agenda : List Task} {task : Task}
    (present : task ∈ agenda) :
    ∃ front suffix, agenda = front ++ task :: suffix := by
  induction agenda with
  | nil => simp at present
  | cons first rest ih =>
      simp only [List.mem_cons] at present
      rcases present with rfl | present
      · exact ⟨[], rest, rfl⟩
      · obtain ⟨front, suffix, hrs⟩ := ih present
        exact ⟨first :: front, suffix, by simp [hrs]⟩

/-- Every task currently present in an agenda is selected at some later stage. -/
theorem eventually_selected_of_mem {agenda : List Task} {task : Task}
    (present : task ∈ agenda) (added : Nat → List Task) :
    ∃ n, selected (run agenda added n) = some task := by
  obtain ⟨front, suffix, rfl⟩ := eq_append_cons_of_mem present
  exact ⟨front.length, selected_after_prefix front suffix task added⟩

/-- A task in a batch appended by the present transition is eventually
selected, independently of all batches appended afterwards. -/
theorem eventually_selected_of_added {agenda before after : List Task} {task : Task}
    (future : Nat → List Task) :
    ∃ n, selected
      (run (advance agenda (before ++ task :: after)) future n) = some task := by
  apply eventually_selected_of_mem (added := future)
  simp [advance]

/-- Global liveness: a task appended by transition `k` is selected by a
strictly later transition of the same run. -/
theorem added_at_eventually_selected (initial : List Task) (added : Nat → List Task)
    (k : Nat) {before after : List Task} {task : Task}
    (batch : added k = before ++ task :: after) :
    ∃ m, k < m ∧ selected (run initial added m) = some task := by
  have present : task ∈ run initial added (k + 1) := by
    simp [run, advance, batch]
  obtain ⟨n, hn⟩ := eventually_selected_of_mem present
    (fun j => added ((k + 1) + j))
  refine ⟨(k + 1) + n, ?_, ?_⟩
  · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (Nat.le_add_right (k + 1) n)
  · rw [run_add]
    exact hn

/-! ## Increasing finite stages and their limit -/

/-- The set-theoretic limit of a sequence of finite saturation stages. -/
def limit (stage : Nat → Finset Task) : Set Task :=
  {task | ∃ n, task ∈ stage n}

@[simp]
theorem mem_limit {stage : Nat → Finset Task} {task : Task} :
    task ∈ limit stage ↔ ∃ n, task ∈ stage n := Iff.rfl

/-- Membership in an increasing sequence of finite stages persists forever. -/
theorem mem_of_mem_stage_of_le {stage : Nat → Finset Task}
    (monotone : Monotone stage) {task : Task} {n m : Nat}
    (present : task ∈ stage n) (hnm : n ≤ m) : task ∈ stage m :=
  Finset.mem_of_subset (monotone hnm) present

/-- Every member of an increasing limit is present at all sufficiently late
finite stages. -/
theorem eventually_mem_stage_of_mem_limit {stage : Nat → Finset Task}
    (monotone : Monotone stage) {task : Task} (present : task ∈ limit stage) :
    ∃ n, ∀ m, n ≤ m → task ∈ stage m := by
  obtain ⟨n, hn⟩ := present
  exact ⟨n, fun m hnm => mem_of_mem_stage_of_le monotone hn hnm⟩

end HOLMS.Labelled.KAgenda
