module

public import DirectedJecker.Neutral

/-!
# The product potential

The reproductive values balance weighted flow across every cut. That
balance puts the sign of the product drift under control of the target
factors, including on a directed kernel.
-/

@[expose] public section

noncomputable section
namespace DirectedJecker
open scoped Classical
variable {n : ℕ}

def factor (v : Fin n → ℝ) (c : ℝ) (i : Fin n) : ℝ :=
  (1 + c * v i)⁻¹

def product (v : Fin n → ℝ) (c : ℝ) (S : State n) : ℝ :=
  ∏ i ∈ S, factor v c i

def barrier (v : Fin n → ℝ) (c : ℝ) (S : State n) : ℝ :=
  1 - product v c S

@[simp] lemma barrier_empty (v : Fin n → ℝ) (c : ℝ) : barrier v c ∅ = 0 := by
  simp [barrier, product]

lemma factor_pos {v : Fin n → ℝ} {c : ℝ} (hv : ∀ i, 0 < v i) (hc : 0 < c) (i : Fin n) :
    0 < factor v c i := inv_pos.mpr (add_pos zero_lt_one (mul_pos hc (hv i)))

lemma factor_lt_one {v : Fin n → ℝ} {c : ℝ} (hv : ∀ i, 0 < v i) (hc : 0 < c) (i : Fin n) :
    factor v c i < 1 := inv_lt_one_of_one_lt₀ (lt_add_of_pos_right _ (mul_pos hc (hv i)))

lemma product_pos {v : Fin n → ℝ} {c : ℝ} (hv : ∀ i, 0 < v i) (hc : 0 < c) (S : State n) :
    0 < product v c S := Finset.prod_pos fun i _ ↦ factor_pos hv hc i

lemma barrier_full_pos (hn : 0 < n) {v : Fin n → ℝ} {c : ℝ}
    (hv : ∀ i, 0 < v i) (hc : 0 < c) : 0 < barrier v c Finset.univ := by
  let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  apply sub_pos.mpr
  obtain ⟨i⟩ := ‹Nonempty (Fin n)›
  calc
    _ < ∏ _ : Fin n, (1:ℝ) := Finset.prod_lt_prod₀
      (fun j _ ↦ factor_pos hv hc j) (fun j _ ↦ (factor_lt_one hv hc j).le)
      ⟨i, Finset.mem_univ _, factor_lt_one hv hc i⟩
    _ = 1 := by simp

lemma factor_mul_den {v : Fin n → ℝ} {c : ℝ} (hv : ∀ i, 0 < v i) (hc : 0 < c) (i : Fin n) :
    factor v c i * (1 + c * v i) = 1 := by
  exact inv_mul_cancel₀ (add_pos zero_lt_one (mul_pos hc (hv i))).ne'

lemma barrier_insert {v : Fin n → ℝ} {c : ℝ} (hv : ∀ i, 0 < v i) (hc : 0 < c)
    {S : State n} {j : Fin n} (hj : j ∉ S) :
    barrier v c (insert j S) - barrier v c S = c * product v c S * v j * factor v c j := by
  have h := factor_mul_den hv hc j
  rw [mul_add, mul_one] at h
  have he : 1 - factor v c j = c * v j * factor v c j := by linear_combination -h
  calc
    _ = product v c S * (1 - factor v c j) := by
      unfold barrier product
      rw [Finset.prod_insert hj]
      ring
    _ = _ := by rw [he]; ring

lemma barrier_erase {v : Fin n → ℝ} {c : ℝ} (hv : ∀ i, 0 < v i) (hc : 0 < c)
    {S : State n} {i : Fin n} (hi : i ∈ S) :
    barrier v c (S.erase i) - barrier v c S = -(c * product v c S * v i) := by
  have he : product v c (S.erase i) = product v c S * (1 + c * v i) := by
    rw [product, product, ← Finset.prod_erase_mul S (factor v c) hi, mul_assoc, factor_mul_den hv hc,
      mul_one]
  unfold barrier
  rw [he]
  ring

lemma barrier_drift {P : Kernel n} {v : Fin n → ℝ} (hb : Balanced P v)
    (hv : ∀ i, 0 < v i) {c : ℝ} (hc : 0 < c) (r : ℝ) (S : State n) :
    drift P r (barrier v c) S =
      c * product v c S * ∑ i ∈ S, ∑ j ∈ Sᶜ, P.weight i j * v j * (r * factor v c j - 1) := by
  rw [drift_apply]
  calc
    _ = c * product v c S * (∑ i ∈ S, ∑ j ∈ Sᶜ,
        (P.weight i j * v j * (r * factor v c j) - P.weight j i * v i)) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
      rw [barrier_insert hv hc (Finset.mem_compl.mp hj), barrier_erase hv hc hi]
      ring
    _ = _ := by
      congr 1
      simp only [Finset.sum_sub_distrib, mul_sub, mul_one, balance_cut hb S]

lemma barrier_drift_nonpos {P : Kernel n} {v : Fin n → ℝ} (hb : Balanced P v)
    (hv : ∀ i, 0 < v i) {c r : ℝ} (hc : 0 < c) (hr : 0 < r)
    (hf : ∀ j, factor v c j ≤ r⁻¹) (S : State n) :
    drift P r (barrier v c) S ≤ 0 := by
  rw [barrier_drift hb hv hc]
  apply mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hc.le (product_pos hv hc S).le)
  refine Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun j _ ↦
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (P.nonneg _ _) (hv j).le) (sub_nonpos.mpr ?_)
  exact (mul_le_mul_of_nonneg_left (hf j) hr.le).trans_eq (mul_inv_cancel₀ hr.ne')

lemma barrier_drift_nonneg {P : Kernel n} {v : Fin n → ℝ} (hb : Balanced P v)
    (hv : ∀ i, 0 < v i) {c r : ℝ} (hc : 0 < c) (hr : 0 < r)
    (hf : ∀ j, r⁻¹ ≤ factor v c j) (S : State n) :
    0 ≤ drift P r (barrier v c) S := by
  rw [barrier_drift hb hv hc]
  apply mul_nonneg (mul_nonneg hc.le (product_pos hv hc S).le)
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (mul_nonneg (P.nonneg _ _) (hv j).le) (sub_nonneg.mpr ?_)
  exact (mul_inv_cancel₀ hr.ne').symm.le.trans (mul_le_mul_of_nonneg_left (hf j) hr.le)

lemma factor_at_site {v : Fin n → ℝ} {r : ℝ} (i : Fin n) (hi : 0 < v i) :
    factor v ((r-1)/v i) i = r⁻¹ := by
  rw [factor, div_mul_cancel₀ _ hi.ne', add_sub_cancel]

lemma factor_antitone {v : Fin n → ℝ} {c : ℝ} (hv : ∀ i, 0 < v i) (hc : 0 < c)
    {i j : Fin n} (h : v i ≤ v j) : factor v c j ≤ factor v c i :=
  inv_anti₀ (add_pos zero_lt_one (mul_pos hc (hv i)))
    (add_le_add_right (mul_le_mul_of_nonneg_left h hc.le) 1)

lemma factor_strictAnti {v : Fin n → ℝ} {c : ℝ} (hv : ∀ i, 0 < v i) (hc : 0 < c)
    {i j : Fin n} (h : v i < v j) : factor v c j < factor v c i :=
  inv_strictAnti₀ (add_pos zero_lt_one (mul_pos hc (hv i)))
    (add_lt_add_right (mul_lt_mul_of_pos_left h hc) 1)

end DirectedJecker
end
