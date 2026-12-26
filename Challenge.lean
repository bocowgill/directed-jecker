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

/-- Neutral singleton fixation gives the positive normalized reproductive
values. Neutral fixation from a set is their sum. -/
theorem reproductive_value_identity (P : Kernel n) (hn : 0 < n) (hc : P.StronglyConnected) :
    (∀ i, 0 < reproductiveValue P i) ∧ (∑ i, reproductiveValue P i) = 1 ∧
    (∀ i, (∑ j, P.weight i j * reproductiveValue P j) =
      P.incoming i * reproductiveValue P i) ∧
    (∀ S, fixation P 1 S = ∑ i ∈ S, reproductiveValue P i) := by
  sorry

/-- Every site minimizing neutral fixation has at most the well-mixed
singleton probability at each beneficial fitness. The inequality is strict
if the kernel is not doubly stochastic. -/
theorem min_reproductive_value_bound (P : Kernel n) (hn : 0 < n) (hc : P.StronglyConnected)
    (m : Fin n) (hm : ∀ j, reproductiveValue P m ≤ reproductiveValue P j) (r : ℝ) (hr : 1 < r) :
    fixation P r {m} ≤ benchmark n r ∧
      (¬ P.DoublyStochastic → fixation P r {m} < benchmark n r) := by
  sorry

/-- Every site maximizing neutral fixation has at least the well-mixed
singleton probability at each beneficial fitness. The inequality is strict
if the kernel is not doubly stochastic. -/
theorem max_reproductive_value_bound (P : Kernel n) (hn : 0 < n) (hc : P.StronglyConnected)
    (m : Fin n) (hm : ∀ j, reproductiveValue P j ≤ reproductiveValue P m) (r : ℝ) (hr : 1 < r) :
    benchmark n r ≤ fixation P r {m} ∧
      (¬ P.DoublyStochastic → benchmark n r < fixation P r {m}) := by
  sorry

/-- For a doubly stochastic kernel the full well-mixed formula holds from
every initial mutant set. -/
theorem doubly_stochastic_fixation (P : Kernel n) (hn : 0 < n) (hc : P.StronglyConnected)
    (hP : P.DoublyStochastic) (r : ℝ) (hr : 1 < r) (S : State n) :
    fixation P r S = (1 - (r⁻¹)^S.card) / (1 - (r⁻¹)^n) := by
  sorry

end DirectedJecker
end
