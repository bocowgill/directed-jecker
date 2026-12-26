module

public import Mathlib

/-!
# Birth–death Moran process on a directed replacement kernel

The entries are real replacement probabilities, including possible
self-replacements. The same row-stochastic kernel is used by both types.
-/

@[expose] public section

noncomputable section
namespace DirectedJecker

open scoped Classical
open Filter Topology

variable {n : ℕ}

abbrev State (n : ℕ) := Finset (Fin n)

/-- Parent i replaces j with probability weight i j. -/
structure Kernel (n : ℕ) where
  weight : Fin n → Fin n → ℝ
  nonneg : ∀ i j, 0 ≤ weight i j
  row_sum : ∀ i, ∑ j, weight i j = 1

/-- Every vertex can reach every other through positive replacement entries. -/
def Kernel.StronglyConnected (P : Kernel n) : Prop :=
  ∀ i j, Relation.ReflTransGen (fun a b ↦ 0 < P.weight a b) i j

/-- The total incoming replacement weight at j. -/
def Kernel.incoming (P : Kernel n) (j : Fin n) : ℝ :=
  ∑ i, P.weight i j

/-- Row-stochasticity is part of the kernel. Isothermality requires column sums one. -/
def Kernel.DoublyStochastic (P : Kernel n) : Prop :=
  ∀ j, P.incoming j = 1

/-- Replace the target by the type of the parent. -/
def move (S : State n) (i j : Fin n) : State n :=
  if i ∈ S then insert j S else S.erase j

def parentFitness (r : ℝ) (S : State n) (i : Fin n) : ℝ :=
  if i ∈ S then r else 1

def totalFitness (r : ℝ) (S : State n) : ℝ :=
  ∑ i, parentFitness r S i

/-- One-step expected score under fitness-proportional reproduction. -/
def step (P : Kernel n) (r : ℝ) (f : State n → ℝ) (S : State n) : ℝ :=
  (∑ i, ∑ j, parentFitness r S i * P.weight i j * f (move S i j)) / totalFitness r S

/-- Probability that all vertices are mutant after k replacement attempts. -/
def within (P : Kernel n) (r : ℝ) : ℕ → State n → ℝ
  | 0, S => if S = Finset.univ then 1 else 0
  | k+1, S => step P r (within P r k) S

/-- Eventual fixation, from the increasing sequence of finite-horizon probabilities. -/
def fixation (P : Kernel n) (r : ℝ) (S : State n) : ℝ :=
  ⨆ k, within P r k S

/-- The reproductive value is the singleton fixation probability at neutral fitness. -/
def reproductiveValue (P : Kernel n) (i : Fin n) : ℝ :=
  fixation P 1 {i}

/-- The well-mixed singleton benchmark for beneficial fitness. -/
def benchmark (n : ℕ) (r : ℝ) : ℝ :=
  (1 - r⁻¹) / (1 - (r⁻¹)^n)

/-- Row-stochasticity makes the total weight over ordered parent-target pairs
equal to the total fitness. -/
lemma pairWeight_sum (P : Kernel n) (r : ℝ) (S : State n) :
    (∑ i, ∑ j, parentFitness r S i * P.weight i j) = totalFitness r S := by
  simp only [← Finset.mul_sum, P.row_sum, mul_one, totalFitness]

lemma parentFitness_nonneg {r : ℝ} (hr : 0 ≤ r) (S : State n) (i : Fin n) :
    0 ≤ parentFitness r S i := by
  unfold parentFitness
  split <;> positivity

lemma totalFitness_pos (hn : 0 < n) {r : ℝ} (hr : 0 < r) (S : State n) :
    0 < totalFitness r S := by
  let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  exact Finset.sum_pos (fun i _ ↦ by unfold parentFitness; split <;> positivity)
    Finset.univ_nonempty

lemma step_mono (P : Kernel n) {r : ℝ} (hr : 0 ≤ r) {f g : State n → ℝ}
    (h : ∀ U, f U ≤ g U) (S : State n) : step P r f S ≤ step P r g S := by
  apply div_le_div_of_nonneg_right _ (Finset.sum_nonneg fun i _ ↦ parentFitness_nonneg hr S i)
  exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_left (h _) (mul_nonneg (parentFitness_nonneg hr S i) (P.nonneg i j))

lemma step_const (P : Kernel n) (hn : 0 < n) {r : ℝ} (hr : 0 < r) (c : ℝ) (S : State n) :
    step P r (fun _ ↦ c) S = c := by
  simp only [step, ← Finset.sum_mul, pairWeight_sum]
  exact mul_div_cancel_left₀ c (totalFitness_pos hn hr S).ne'

@[simp] lemma move_empty (i j : Fin n) : move ∅ i j = ∅ := by simp [move]

@[simp] lemma move_full (i j : Fin n) : move Finset.univ i j = Finset.univ := by simp [move]

lemma step_empty (P : Kernel n) (hn : 0 < n) {r : ℝ} (hr : 0 < r) (f : State n → ℝ) :
    step P r f ∅ = f ∅ := by
  simpa only [step, move_empty] using step_const P hn hr (f ∅) ∅

lemma step_full (P : Kernel n) (hn : 0 < n) {r : ℝ} (hr : 0 < r) (f : State n → ℝ) :
    step P r f Finset.univ = f Finset.univ := by
  simpa only [step, move_full] using step_const P hn hr (f Finset.univ) Finset.univ

lemma within_empty (P : Kernel n) (hn : 0 < n) {r : ℝ} (hr : 0 < r) (k : ℕ) :
    within P r k ∅ = 0 := by
  let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  induction k with
  | zero => simp [within, Ne.symm Finset.univ_nonempty.ne_empty]
  | succ k ih => rw [within, step_empty P hn hr, ih]

lemma within_full (P : Kernel n) (hn : 0 < n) {r : ℝ} (hr : 0 < r) (k : ℕ) :
    within P r k Finset.univ = 1 := by
  induction k with
  | zero => simp [within]
  | succ k ih => rw [within, step_full P hn hr, ih]

lemma within_nonneg (P : Kernel n) (hn : 0 < n) {r : ℝ} (hr : 0 < r) (k : ℕ) (S : State n) :
    0 ≤ within P r k S := by
  induction k generalizing S with
  | zero => unfold within; split <;> positivity
  | succ k ih =>
    rw [within, ← step_const P hn hr 0 S]
    exact step_mono P hr.le ih S

lemma within_le_one (P : Kernel n) (hn : 0 < n) {r : ℝ} (hr : 0 < r) (k : ℕ) (S : State n) :
    within P r k S ≤ 1 := by
  induction k generalizing S with
  | zero => unfold within; split <;> norm_num
  | succ k ih =>
    rw [within, ← step_const P hn hr 1 S]
    exact step_mono P hr.le ih S

lemma within_mono (P : Kernel n) (hn : 0 < n) {r : ℝ} (hr : 0 < r) (S : State n) :
    Monotone (fun k ↦ within P r k S) := by
  apply monotone_nat_of_le_succ
  intro k
  induction k generalizing S with
  | zero =>
    by_cases h : S = Finset.univ
    · subst S; rw [within_full P hn hr, within_full P hn hr]
    · simpa only [within, ite_eq_right h] using within_nonneg P hn hr 1 S
  | succ k ih =>
    change step P r (within P r k) S ≤ step P r (within P r (k+1)) S
    exact step_mono P hr.le ih S

lemma tendsto_within (P : Kernel n) (hn : 0 < n) {r : ℝ} (hr : 0 < r) (S : State n) :
    Tendsto (fun k ↦ within P r k S) atTop (𝓝 (fixation P r S)) :=
  tendsto_atTop_ciSup (within_mono P hn hr S) ⟨1, by rintro _ ⟨k,rfl⟩; exact within_le_one P hn hr k S⟩

lemma fixation_step (P : Kernel n) (hn : 0 < n) {r : ℝ} (hr : 0 < r) (S : State n) :
    step P r (fixation P r) S = fixation P r S := by
  have h := tendsto_finsetSum Finset.univ (fun i _ ↦
    tendsto_finsetSum Finset.univ (fun j _ ↦
      (tendsto_within P hn hr (move S i j)).const_mul (parentFitness r S i * P.weight i j)))
  have he : Tendsto (fun k ↦ within P r (k+1) S) atTop (𝓝 (step P r (fixation P r) S)) := by
    simpa only [within, step] using h.div_const (totalFitness r S)
  exact tendsto_nhds_unique he ((tendsto_within P hn hr S).comp (tendsto_add_atTop_nat 1))

lemma fixation_empty (P : Kernel n) (hn : 0 < n) {r : ℝ} (hr : 0 < r) :
    fixation P r ∅ = 0 := by simp [fixation, within_empty P hn hr]

lemma fixation_full (P : Kernel n) (hn : 0 < n) {r : ℝ} (hr : 0 < r) :
    fixation P r Finset.univ = 1 := by simp [fixation, within_full P hn hr]

end DirectedJecker
end
