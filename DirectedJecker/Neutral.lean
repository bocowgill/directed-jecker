module

public import DirectedJecker.Drift

/-!
# Reproductive values

A normalized positive null vector of the incoming-weight balance operator
exists by finite-dimensional linear algebra and strong connectivity. Its
sum over mutant sites is harmonic at neutrality, which identifies it with
neutral fixation from the finite-horizon process.
-/

@[expose] public section

noncomputable section
namespace DirectedJecker
open scoped Classical
variable {n : ℕ}

def Balanced (P : Kernel n) (v : Fin n → ℝ) : Prop :=
  ∀ i, (∑ j, P.weight i j * v j) = P.incoming i * v i

lemma incoming_nonneg (P : Kernel n) (i : Fin n) : 0 ≤ P.incoming i :=
  Finset.sum_nonneg fun j _ ↦ P.nonneg j i

/-- Column sums of this linear map are zero. -/
def balanceOp (P : Kernel n) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun v i := (∑ j, P.weight i j * v j) - P.incoming i * v i
  map_add' v w := by
    funext i
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' c v := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm _ c,
      mul_sub, ← Finset.mul_sum]

lemma balanceOp_apply (P : Kernel n) (v : Fin n → ℝ) (i : Fin n) :
    balanceOp P v i = (∑ j, P.weight i j * v j) - P.incoming i * v i := rfl

lemma sum_balanceOp (P : Kernel n) (v : Fin n → ℝ) : (∑ i, balanceOp P v i) = 0 := by
  rw [Finset.sum_congr rfl (fun i _ ↦ balanceOp_apply P v i), Finset.sum_sub_distrib,
    Finset.sum_comm]
  simp only [Kernel.incoming, Finset.sum_mul, sub_self]

lemma exists_balanced_nonzero (P : Kernel n) (hn : 0 < n) :
    ∃ v : Fin n → ℝ, v ≠ 0 ∧ Balanced P v := by
  let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hns : ¬ Function.Surjective (balanceOp P) := by
    intro hs
    obtain ⟨v,hv⟩ := hs (fun _ ↦ 1)
    have ht := sum_balanceOp P v
    rw [hv] at ht
    simp [Nat.ne_of_gt hn] at ht
  have hni : ¬ Function.Injective (balanceOp P) := by
    intro hi
    exact hns ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi)
  obtain ⟨v,w,he,hne⟩ := Function.not_injective_iff.mp hni
  refine ⟨v-w, sub_ne_zero.mpr hne, fun i ↦ sub_eq_zero.mp ?_⟩
  have h : balanceOp P (v-w) = 0 := by rw [map_sub, he, sub_self]
  rw [← balanceOp_apply, h, Pi.zero_apply]

lemma balanced_abs {P : Kernel n} {v : Fin n → ℝ} (hv : Balanced P v) :
    Balanced P (fun i ↦ |v i|) := by
  let w : Fin n → ℝ := fun i ↦ |v i|
  have hw (i) : 0 ≤ balanceOp P w i := by
    rw [balanceOp_apply]
    apply sub_nonneg.mpr
    calc
      P.incoming i * w i = |∑ j, P.weight i j * v j| := by
        rw [hv i, abs_mul, abs_of_nonneg (incoming_nonneg P i)]
      _ ≤ ∑ j, P.weight i j * w j := by
        simpa only [w, abs_mul, abs_of_nonneg (P.nonneg i _)] using
          (Finset.abs_sum_le_sum_abs (fun j ↦ P.weight i j * v j) Finset.univ)
  intro i
  exact sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hw j).mp
    (sum_balanceOp P w) i (Finset.mem_univ _))

lemma balanced_pos {P : Kernel n} (hc : P.StronglyConnected) {v : Fin n → ℝ}
    (hv : Balanced P v) (hnonneg : ∀ i, 0 ≤ v i) (hne : v ≠ 0) (i : Fin n) : 0 < v i := by
  apply lt_of_le_of_ne (hnonneg i)
  intro hi
  apply hne
  funext j
  have zeroneighbor {a b : Fin n} (he : 0 < P.weight a b) (ha : v a = 0) : v b = 0 := by
    have hh := hv a
    rw [ha, mul_zero] at hh
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      mul_nonneg (P.nonneg a k) (hnonneg k)).mp hh b (Finset.mem_univ _)
    exact (mul_eq_zero.mp hterm).resolve_left he.ne'
  have path := hc i j
  induction path with
  | refl => exact hi.symm
  | tail _ he ih => exact zeroneighbor he ih

lemma exists_reproductive_weights {P : Kernel n} (hn : 0 < n) (hc : P.StronglyConnected) :
    ∃ v : Fin n → ℝ, (∀ i, 0 < v i) ∧ (∑ i, v i) = 1 ∧ Balanced P v := by
  let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  obtain ⟨w,hw₀,hw⟩ := exists_balanced_nonzero P hn
  let a : Fin n → ℝ := fun i ↦ |w i|
  have ha₀ : a ≠ 0 := by
    intro he
    apply hw₀
    funext i
    exact abs_eq_zero.mp (congrFun he i)
  have ha : Balanced P a := balanced_abs hw
  have hpos := balanced_pos hc ha (fun i ↦ abs_nonneg (w i)) ha₀
  let z := ∑ i, a i
  have hz : 0 < z := Finset.sum_pos (fun i _ ↦ hpos i) Finset.univ_nonempty
  refine ⟨fun i ↦ a i / z, fun i ↦ div_pos (hpos i) hz, ?_, ?_⟩
  · rw [← Finset.sum_div, div_self hz.ne']
  · intro i
    simpa only [← mul_div_assoc, ← Finset.sum_div] using congrArg (fun x : ℝ ↦ x / z) (ha i)

lemma balance_cut {P : Kernel n} {v : Fin n → ℝ} (hv : Balanced P v) (S : State n) :
    (∑ i ∈ S, ∑ j ∈ Sᶜ, P.weight i j * v j) =
      ∑ i ∈ S, ∑ j ∈ Sᶜ, P.weight j i * v i := by
  have h := Finset.sum_congr (s₁ := S) rfl fun i _ ↦ hv i
  simp only [Kernel.incoming, Finset.sum_mul] at h
  have hl : (∑ i ∈ S, ∑ j, P.weight i j * v j) =
      ∑ i ∈ S, ((∑ j ∈ S, P.weight i j * v j) + ∑ j ∈ Sᶜ, P.weight i j * v j) :=
    Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_add_sum_compl S _).symm
  have hr : (∑ i ∈ S, ∑ j, P.weight j i * v i) =
      ∑ i ∈ S, ((∑ j ∈ S, P.weight j i * v i) + ∑ j ∈ Sᶜ, P.weight j i * v i) :=
    Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_add_sum_compl S _).symm
  rw [hl, hr] at h
  simp only [Finset.sum_add_distrib] at h
  have he : (∑ i ∈ S, ∑ j ∈ S, P.weight i j * v j) =
      ∑ i ∈ S, ∑ j ∈ S, P.weight j i * v i := Finset.sum_comm
  linarith only [h,he]

lemma neutral_sum_drift {P : Kernel n} {v : Fin n → ℝ} (hv : Balanced P v) (S : State n) :
    drift P 1 (fun R ↦ ∑ i ∈ R, v i) S = 0 := by
  have he (i : Fin n) (hi : i ∈ S) :
      (∑ k ∈ S.erase i, v k) - (∑ k ∈ S, v k) = -v i := by
    linarith only [Finset.sum_erase_add S v hi]
  rw [drift_apply]
  calc
    _ = ∑ i ∈ S, ∑ j ∈ Sᶜ, (P.weight i j * v j - P.weight j i * v i) := by
      refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.sum_insert (Finset.mem_compl.mp hj), he i hi]
      ring
    _ = 0 := by simp only [Finset.sum_sub_distrib, balance_cut hv S, sub_self]

lemma neutral_fixation_eq_sum {P : Kernel n} (hn : 0 < n) (hc : P.StronglyConnected)
    {v : Fin n → ℝ} (hv : Balanced P v) (hs : ∑ i, v i = 1) (S : State n) :
    fixation P 1 S = ∑ i ∈ S, v i := by
  simpa only [hs, one_mul] using
    (harmonic_fixation hn hc (by norm_num : (0:ℝ) < 1) (fun R ↦ ∑ i ∈ R, v i)
      (by simp) (neutral_sum_drift hv) S).symm

/-- Neutral singleton fixation gives the positive normalized reproductive
values. Neutral fixation from a set is their sum. -/
theorem reproductive_value_identity (P : Kernel n) (hn : 0 < n) (hc : P.StronglyConnected) :
    (∀ i, 0 < reproductiveValue P i) ∧ (∑ i, reproductiveValue P i) = 1 ∧
    (∀ i, (∑ j, P.weight i j * reproductiveValue P j) =
      P.incoming i * reproductiveValue P i) ∧
    (∀ S, fixation P 1 S = ∑ i ∈ S, reproductiveValue P i) := by
  obtain ⟨v,hpos,hs,hv⟩ := exists_reproductive_weights hn hc
  have he : reproductiveValue P = v := by
    funext i
    simp [reproductiveValue, neutral_fixation_eq_sum hn hc hv hs]
  rw [he]
  exact ⟨hpos, hs, hv, neutral_fixation_eq_sum hn hc hv hs⟩

lemma reproductive_const_of_double {P : Kernel n} (hn : 0 < n) (hc : P.StronglyConnected)
    (hd : P.DoublyStochastic) (i : Fin n) : reproductiveValue P i = (n : ℝ)⁻¹ := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hv : Balanced P (fun _ ↦ (n : ℝ)⁻¹) := fun j ↦ by
    simp only [← Finset.sum_mul, P.row_sum, hd j]
  have hs : (∑ _ : Fin n, (n : ℝ)⁻¹) = 1 := by
    simp [Finset.sum_const, nsmul_eq_mul, hn']
  simpa [reproductiveValue] using neutral_fixation_eq_sum hn hc hv hs {i}

lemma double_of_reproductive_const {P : Kernel n} (hn : 0 < n) (hc : P.StronglyConnected)
    (i : Fin n) (hv : ∀ j, reproductiveValue P j = reproductiveValue P i) :
    P.DoublyStochastic := by
  have h := reproductive_value_identity P hn hc
  intro j
  have e := h.2.2.1 j
  simp only [hv, ← Finset.sum_mul, P.row_sum] at e
  exact mul_right_cancel₀ (h.1 i).ne' e.symm

end DirectedJecker
end
