module

public import DirectedJecker.Product

/-!
# Weighted directed Jecker bounds

The sites are chosen by neutral fixation and are the same for all
beneficial fitness values. Both comparisons are strict off the isothermal
class. In that class the closed form depends only on mutant cardinality.
-/

@[expose] public section

noncomputable section
namespace DirectedJecker
open scoped Classical
variable {n : ℕ}

lemma benchmark_denom_pos (hn : 0 < n) {r : ℝ} (hr : 1 < r) :
    0 < 1 - (r⁻¹)^n :=
  sub_pos.mpr (pow_lt_one₀ (inv_pos.mpr (zero_lt_one.trans hr)).le (inv_lt_one_of_one_lt₀ hr) hn.ne')

/-- For a doubly stochastic kernel the full well-mixed formula holds from
every initial mutant set. -/
theorem doubly_stochastic_fixation (P : Kernel n) (hn : 0 < n) (hc : P.StronglyConnected)
    (hP : P.DoublyStochastic) (r : ℝ) (hr : 1 < r) (S : State n) :
    fixation P r S = (1 - (r⁻¹)^S.card) / (1 - (r⁻¹)^n) := by
  let v := reproductiveValue P
  let c := (r - 1) / (n : ℝ)⁻¹
  obtain ⟨hv, _, hb, _⟩ := reproductive_value_identity P hn hc
  have hc' : 0 < c := div_pos (sub_pos.mpr hr)
    (inv_pos.mpr (by exact_mod_cast hn))
  have hr' : 0 < r := zero_lt_one.trans hr
  have hf (i : Fin n) : factor v c i = r⁻¹ := by
    have hvi : v i = (n : ℝ)⁻¹ := reproductive_const_of_double hn hc hP i
    have he : c = (r - 1) / v i := by rw [hvi]
    rw [he]
    exact factor_at_site i (hv i)
  have hd (T) : drift P r (barrier v c) T = 0 := by
    rw [barrier_drift (v := v) hb hv hc']
    simp [hf, mul_inv_cancel₀ hr'.ne']
  have he := harmonic_fixation hn hc hr' (barrier v c) (barrier_empty v c) hd S
  apply (eq_div_iff (benchmark_denom_pos hn hr).ne').mpr
  simpa only [barrier, product, hf, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    mul_comm (fixation P r S)] using he.symm

/-- Every site minimizing neutral fixation has at most the well-mixed
singleton probability at each beneficial fitness. The inequality is strict
if the kernel is not doubly stochastic. -/
theorem min_reproductive_value_bound (P : Kernel n) (hn : 0 < n) (hc : P.StronglyConnected)
    (m : Fin n) (hm : ∀ j, reproductiveValue P m ≤ reproductiveValue P j) (r : ℝ) (hr : 1 < r) :
    fixation P r {m} ≤ benchmark n r ∧
      (¬ P.DoublyStochastic → fixation P r {m} < benchmark n r) := by
  let v := reproductiveValue P
  let c := (r-1) / v m
  obtain ⟨hv, _, hb, _⟩ := reproductive_value_identity P hn hc
  have hc' : 0 < c := div_pos (sub_pos.mpr hr) (hv m)
  have hr' : 0 < r := zero_lt_one.trans hr
  have hfm : factor v c m = r⁻¹ := factor_at_site m (hv m)
  have hfa (j) : factor v c j ≤ r⁻¹ :=
    (factor_antitone hv hc' (hm j)).trans_eq hfm
  have hK : 0 < barrier v c Finset.univ := barrier_full_pos hn hv hc'
  have hd := barrier_drift_nonpos hb hv hc' hr' hfa
  have hfix : fixation P r {m} ≤ (1 - r⁻¹) / barrier v c Finset.univ := by
    apply (le_div_iff₀ hK).mpr
    have h := compare_fixation_rev hn hc hr' (barrier v c) (barrier_empty v c) hd {m}
    simpa only [mul_comm (fixation P r {m}), barrier, product, Finset.prod_singleton, hfm] using h
  have hnum : 0 < 1 - r⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hr)
  have hprod : product v c Finset.univ ≤ (r⁻¹)^n := by
    calc
      _ ≤ ∏ _ : Fin n, r⁻¹ := Finset.prod_le_prod₀
        (fun j _ ↦ (factor_pos hv hc' j).le) (fun j _ ↦ hfa j)
      _ = _ := by simp
  refine ⟨hfix.trans (div_le_div_of_nonneg_left hnum.le (benchmark_denom_pos hn hr)
    (sub_le_sub_left hprod 1)), fun hnd ↦ ?_⟩
  have hdiff : ∃ j, v j ≠ v m := by
    by_contra! h
    exact hnd (double_of_reproductive_const hn hc m h)
  obtain ⟨j,hj⟩ := hdiff
  have hfj : factor v c j < r⁻¹ :=
    (factor_strictAnti hv hc' (lt_of_le_of_ne (hm j) hj.symm)).trans_eq hfm
  have hprod' : product v c Finset.univ < (r⁻¹)^n := by
    calc
      _ < ∏ _ : Fin n, r⁻¹ := Finset.prod_lt_prod₀
        (fun k _ ↦ factor_pos hv hc' k) (fun k _ ↦ hfa k) ⟨j, Finset.mem_univ _, hfj⟩
      _ = _ := by simp
  exact hfix.trans_lt (div_lt_div_of_pos_left hnum (benchmark_denom_pos hn hr)
    (sub_lt_sub_left hprod' 1))

/-- Every site maximizing neutral fixation has at least the well-mixed
singleton probability at each beneficial fitness. The inequality is strict
if the kernel is not doubly stochastic. -/
theorem max_reproductive_value_bound (P : Kernel n) (hn : 0 < n) (hc : P.StronglyConnected)
    (m : Fin n) (hm : ∀ j, reproductiveValue P j ≤ reproductiveValue P m) (r : ℝ) (hr : 1 < r) :
    benchmark n r ≤ fixation P r {m} ∧
      (¬ P.DoublyStochastic → benchmark n r < fixation P r {m}) := by
  let v := reproductiveValue P
  let c := (r-1) / v m
  obtain ⟨hv, _, hb, _⟩ := reproductive_value_identity P hn hc
  have hc' : 0 < c := div_pos (sub_pos.mpr hr) (hv m)
  have hr' : 0 < r := zero_lt_one.trans hr
  have hfm : factor v c m = r⁻¹ := factor_at_site m (hv m)
  have hfa (j) : r⁻¹ ≤ factor v c j :=
    hfm.symm.le.trans (factor_antitone hv hc' (hm j))
  have hK : 0 < barrier v c Finset.univ := barrier_full_pos hn hv hc'
  have hd := barrier_drift_nonneg hb hv hc' hr' hfa
  have hfix : (1 - r⁻¹) / barrier v c Finset.univ ≤ fixation P r {m} := by
    apply (div_le_iff₀ hK).mpr
    have h := compare_fixation hn hc hr' (barrier v c) (barrier_empty v c) hd {m}
    simpa only [mul_comm (fixation P r {m}), barrier, product, Finset.prod_singleton, hfm] using h
  have hnum : 0 < 1 - r⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hr)
  have hprod : (r⁻¹)^n ≤ product v c Finset.univ := by
    calc
      _ = ∏ _ : Fin n, r⁻¹ := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ ↦ (inv_pos.mpr hr').le) (fun j _ ↦ hfa j)
  refine ⟨(div_le_div_of_nonneg_left hnum.le hK (sub_le_sub_left hprod 1)).trans hfix,
    fun hnd ↦ ?_⟩
  have hdiff : ∃ j, v j ≠ v m := by
    by_contra! h
    exact hnd (double_of_reproductive_const hn hc m h)
  obtain ⟨j,hj⟩ := hdiff
  have hfj : r⁻¹ < factor v c j :=
    hfm.symm.le.trans_lt (factor_strictAnti hv hc' (lt_of_le_of_ne (hm j) hj))
  have hprod' : (r⁻¹)^n < product v c Finset.univ := by
    calc
      _ = ∏ _ : Fin n, r⁻¹ := by simp
      _ < _ := Finset.prod_lt_prod₀
        (fun _ _ ↦ inv_pos.mpr hr') (fun k _ ↦ hfa k) ⟨j, Finset.mem_univ _, hfj⟩
  exact (div_lt_div_of_pos_left hnum hK (sub_lt_sub_left hprod' 1)).trans_le hfix

end DirectedJecker
end
