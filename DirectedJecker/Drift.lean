module

public import DirectedJecker.Model

/-!
# The finite Dirichlet comparison

The drift keeps the unnormalized gain and loss terms across the cut.
Every nonconstant state has a possible loss by strong connectivity.
-/

@[expose] public section

noncomputable section
namespace DirectedJecker
open scoped Classical

variable {n : ℕ}

/-- Unnormalized drift, with mutant-to-resident and resident-to-mutant terms
paired across the cut. -/
def drift (P : Kernel n) (r : ℝ) : (State n → ℝ) →ₗ[ℝ] (State n → ℝ) where
  toFun f S := ∑ i ∈ S, ∑ j ∈ Sᶜ,
    (r * P.weight i j * (f (insert j S) - f S) + P.weight j i * (f (S.erase i) - f S))
  map_add' f g := by
    funext S
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  map_smul' c f := by
    funext S
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

lemma drift_apply (P : Kernel n) (r : ℝ) (f : State n → ℝ) (S : State n) :
    drift P r f S = ∑ i ∈ S, ∑ j ∈ Sᶜ,
      (r * P.weight i j * (f (insert j S) - f S) + P.weight j i * (f (S.erase i) - f S)) :=
  rfl

lemma drift_full_sum (P : Kernel n) (r : ℝ) (f : State n → ℝ) (S : State n) :
    drift P r f S = ∑ i, ∑ j, parentFitness r S i * P.weight i j * (f (move S i j) - f S) := by
  let term i j := parentFitness r S i * P.weight i j * (f (move S i j) - f S)
  have gain (i : Fin n) (hi : i ∈ S) : (∑ j, term i j) =
      ∑ j ∈ Sᶜ, r * P.weight i j * (f (insert j S) - f S) := by
    rw [← Finset.sum_add_sum_compl S (term i)]
    have hz : (∑ j ∈ S, term i j) = 0 := Finset.sum_eq_zero fun j hj ↦ by
      simp [term, move, hi, Finset.insert_eq_of_mem hj]
    rw [hz, zero_add]
    simp [term, parentFitness, move, hi]
  have loss (j : Fin n) (hj : j ∈ Sᶜ) : (∑ i, term j i) =
      ∑ i ∈ S, P.weight j i * (f (S.erase i) - f S) := by
    have hj' := Finset.mem_compl.mp hj
    rw [← Finset.sum_add_sum_compl S (term j)]
    have hz : (∑ i ∈ Sᶜ, term j i) = 0 := Finset.sum_eq_zero fun i hi ↦ by
      simp [term, move, hj', Finset.erase_eq_of_notMem (Finset.mem_compl.mp hi)]
    rw [hz, add_zero]
    simp [term, parentFitness, move, hj']
  change drift P r f S = ∑ i, ∑ j, term i j
  rw [← Finset.sum_add_sum_compl S (fun i ↦ ∑ j, term i j)]
  rw [Finset.sum_congr rfl gain, Finset.sum_congr rfl loss, drift_apply]
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := S) (t := Sᶜ)
    (f := fun i j ↦ P.weight j i * (f (S.erase i) - f S))]

lemma drift_eq_step (P : Kernel n) (hn : 0 < n) {r : ℝ} (hr : 0 < r)
    (f : State n → ℝ) (S : State n) :
    drift P r f S = totalFitness r S * (step P r f S - f S) := by
  rw [drift_full_sum, step, mul_sub, mul_comm (totalFitness r S) (_ / _),
    div_mul_cancel₀ _ (totalFitness_pos hn hr S).ne']
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, pairWeight_sum]

@[simp] lemma fixation_drift (P : Kernel n) (hn : 0 < n) {r : ℝ} (hr : 0 < r) (S : State n) :
    drift P r (fixation P r) S = 0 := by
  simp [drift_eq_step P hn hr, fixation_step P hn hr]

lemma loss_edge {P : Kernel n} (hc : P.StronglyConnected) {S : State n}
    (h₀ : S ≠ ∅) (h₁ : S ≠ Finset.univ) :
    ∃ i ∈ S, ∃ j ∈ Sᶜ, 0 < P.weight j i := by
  obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr h₀
  obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr
    (show Sᶜ ≠ ∅ by simpa using h₁)
  by_contra! impossible
  have closed {a b : Fin n} (he : 0 < P.weight a b) (hb : b ∈ S) : a ∈ S := by
    by_contra ha
    exact (impossible b hb a (Finset.mem_compl.mpr ha)).not_gt he
  have path := hc j i
  have hmem : j ∈ S := path.head_induction_on (motive := fun a _ ↦ a ∈ S) hi
    (fun he _ ih ↦ closed he ih)
  exact (Finset.mem_compl.mp hj) hmem

/-- A finite subharmonic score cannot exceed both boundary values. -/
lemma maximum_principle {P : Kernel n} (hc : P.StronglyConnected) {r : ℝ} (hr : 0 ≤ r)
    {f : State n → ℝ} (hd : ∀ S, 0 ≤ drift P r f S) {c : ℝ}
    (h₀ : f ∅ ≤ c) (h₁ : f Finset.univ ≤ c) (T : State n) : f T ≤ c := by
  obtain ⟨W, _, hw⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  let M := Finset.univ.filter fun S : State n ↦ f S = f W
  have hw' : W ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  obtain ⟨S, hs, hmin⟩ := Finset.exists_min_image M Finset.card ⟨W,hw'⟩
  have he : f S = f W := (Finset.mem_filter.mp hs).2
  have hmax (R) : f R ≤ f S := (hw R (Finset.mem_univ _)).trans_eq he.symm
  refine (hmax T).trans ?_
  by_cases hS₀ : S = ∅
  · exact hS₀.symm ▸ h₀
  by_cases hS₁ : S = Finset.univ
  · exact hS₁.symm ▸ h₁
  obtain ⟨i, hi, j, hj, hji⟩ := loss_edge hc hS₀ hS₁
  have hlt : f (S.erase i) < f S := by
    refine lt_of_le_of_ne (hmax _) fun hneq ↦ ?_
    exact (Finset.card_erase_lt_of_mem hi).not_ge
      (hmin _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hneq.trans he⟩))
  have gain (u v) : r * P.weight u v * (f (insert v S) - f S) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hr (P.nonneg _ _)) (sub_nonpos.mpr (hmax _))
  have loss (u v) : P.weight v u * (f (S.erase u) - f S) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (P.nonneg _ _) (sub_nonpos.mpr (hmax _))
  have pair (u v) : r * P.weight u v * (f (insert v S) - f S) +
      P.weight v u * (f (S.erase u) - f S) ≤ 0 := add_nonpos (gain _ _) (loss _ _)
  apply False.elim ((hd S).not_gt ?_)
  rw [drift_apply]
  exact Finset.sum_neg' (fun u _ ↦ Finset.sum_nonpos fun v _ ↦ pair u v)
    ⟨i, hi, Finset.sum_neg' (fun v _ ↦ pair i v)
      ⟨j, hj, add_neg_of_nonpos_of_neg (gain _ _) (mul_neg_of_pos_of_neg hji (sub_neg.mpr hlt))⟩⟩

lemma compare_fixation {P : Kernel n} (hn : 0 < n) (hc : P.StronglyConnected)
    {r : ℝ} (hr : 0 < r) (f : State n → ℝ) (h₀ : f ∅ = 0)
    (hd : ∀ S, 0 ≤ drift P r f S) (S : State n) :
    f S ≤ f Finset.univ * fixation P r S := by
  apply sub_nonpos.mp
  refine maximum_principle hc hr.le (f := f - f Finset.univ • fixation P r)
    (fun T ↦ ?_) (by simp [h₀, fixation_empty P hn hr]) (by simp [fixation_full P hn hr]) S
  simpa [map_sub, map_smul, fixation_drift P hn hr] using hd T

lemma compare_fixation_rev {P : Kernel n} (hn : 0 < n) (hc : P.StronglyConnected)
    {r : ℝ} (hr : 0 < r) (f : State n → ℝ) (h₀ : f ∅ = 0)
    (hd : ∀ S, drift P r f S ≤ 0) (S : State n) :
    f Finset.univ * fixation P r S ≤ f S := by
  have h := compare_fixation hn hc hr (-f) (by simp [h₀])
    (fun T ↦ by simpa [map_neg] using hd T) S
  simpa only [Pi.neg_apply, neg_mul, neg_le_neg_iff] using h

lemma harmonic_fixation {P : Kernel n} (hn : 0 < n) (hc : P.StronglyConnected)
    {r : ℝ} (hr : 0 < r) (f : State n → ℝ) (h₀ : f ∅ = 0)
    (hd : ∀ S, drift P r f S = 0) (S : State n) :
    f S = f Finset.univ * fixation P r S :=
  le_antisymm (compare_fixation hn hc hr f h₀ (fun T ↦ (hd T).ge) S)
    (compare_fixation_rev hn hc hr f h₀ (fun T ↦ (hd T).le) S)

end DirectedJecker
end
