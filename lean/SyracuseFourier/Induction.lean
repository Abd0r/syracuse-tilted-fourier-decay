import SyracuseFourier.Escape

/-!
# Induction in the Depth

This file formalizes Section 5 of the paper:
- Chernoff / Markov bound on `P(A_H ≤ L * d)`
- Main recurrence `M(d) ≤ (1 - δ * (1 - f_d)) * M(d - H - 2)`
- Strong induction yielding `M(d) ≤ 2 * d ^ (-γ)` for all `d ≥ 1`
-/

noncomputable section

open Complex Real

namespace SyracuseFourier

/-- Moment generating function `μ(x) = p x / (1 - q x)` for `x ∈ (0, 1)`. -/
def mgf (p x : ℝ) : ℝ :=
  p * x / (1 - (1 - p) * x)

/-- Rate function `κ(x) = θ log μ(x) - L log x`. -/
def kappa (p θ L x : ℝ) : ℝ :=
  θ * Real.log (mgf p x) - L * Real.log x

/-- Existence of a rational `x ∈ (0, 1)` with `κ(x) < 0` when `θ * α > L`. -/
lemma exists_neg_kappa {p θ L : ℝ} (hp0 : 0 < p) (_hp1 : p < 1) (_hθ0 : 0 < θ) (_hθ1 : θ < 1)
    (h_drift : L < θ * (1 / p)) :
    ∃ x : ℝ, 0 < x ∧ x < 1 ∧ kappa p θ L x < 0 := by
  have h_mgf_1 : mgf p 1 = 1 := by
    unfold mgf
    have hp_ne : p ≠ 0 := ne_of_gt hp0
    field_simp [hp_ne]
    ring
  have h_kap_1 : kappa p θ L 1 = 0 := by
    unfold kappa
    rw [h_mgf_1, Real.log_one]
    ring
  have h_deriv_mgf : HasDerivAt (mgf p) (1 / p) 1 := by
    unfold mgf
    have h_num : HasDerivAt (fun x : ℝ => p * x) p 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).const_mul p
    have h_den : HasDerivAt (fun x : ℝ => 1 - (1 - p) * x) (-(1 - p)) 1 := by
      simpa using ((hasDerivAt_id (1 : ℝ)).const_mul (1 - p)).const_sub 1
    have h_den_ne : 1 - (1 - p) * (1 : ℝ) ≠ 0 := by linarith
    have h_q := h_num.div h_den h_den_ne
    convert h_q using 1
    field_simp [ne_of_gt hp0]
    ring
  have h_deriv_log_mgf : HasDerivAt (fun x => Real.log (mgf p x)) (1 / p) 1 := by
    simpa [Function.comp_def, h_mgf_1] using
      (Real.hasDerivAt_log (by rw [h_mgf_1]; norm_num)).comp 1 h_deriv_mgf
  have h_deriv_log : HasDerivAt Real.log 1 1 := by
    simpa using Real.hasDerivAt_log (by norm_num : (1 : ℝ) ≠ 0)
  have h_deriv_kap : HasDerivAt (kappa p θ L) (θ * (1 / p) - L) 1 := by
    unfold kappa
    convert (h_deriv_log_mgf.const_mul θ).sub (h_deriv_log.const_mul L) using 1
    simp [mul_one]
  have h_pos : 0 < θ * (1 / p) - L := sub_pos.mpr h_drift
  have h_tendsto := h_deriv_kap.tendsto_slope_zero_left
  have h_ev_pos : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Iio (0 : ℝ)),
      0 < t⁻¹ • (kappa p θ L (1 + t) - kappa p θ L 1) :=
    h_tendsto.eventually (lt_mem_nhds h_pos)
  have h_ev_neg : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Iio (0 : ℝ)), t < 0 :=
    eventually_nhdsWithin_of_forall fun _ ht => ht
  have h_ev_gt : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Iio (0 : ℝ)), (-1 : ℝ) < t :=
    nhdsWithin_le_nhds (lt_mem_nhds (by norm_num : (-1 : ℝ) < 0))
  obtain ⟨t, ht_pos, ht_neg, ht_gt⟩ := (h_ev_pos.and (h_ev_neg.and h_ev_gt)).exists
  refine ⟨1 + t, by linarith, by linarith, ?_⟩
  rw [h_kap_1, sub_zero, smul_eq_mul] at ht_pos
  have : kappa p θ L (1 + t) = (t⁻¹ * kappa p θ L (1 + t)) * t := by
    field_simp [ne_of_lt ht_neg]
  nlinarith

lemma tsum_mgf_step {p x : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hx0 : 0 < x) (hx1 : x < 1) :
    ∑' k : ℕ, p * (1 - p) ^ k * x ^ ((k + 1 : ℕ) : ℝ) = mgf p x := by
  have hqx : ‖(1 - p) * x‖ < 1 := by
    rw [Real.norm_of_nonneg (mul_nonneg (by linarith) (le_of_lt hx0))]
    nlinarith
  have h_eq : (fun k : ℕ => p * (1 - p) ^ k * x ^ ((k + 1 : ℕ) : ℝ)) =
      fun k : ℕ => (p * x) * ((1 - p) * x) ^ k := by
    ext k
    rw [Real.rpow_natCast, pow_succ, mul_pow]
    ring
  rw [h_eq, tsum_mul_left, tsum_geometric_of_norm_lt_one hqx]
  unfold mgf
  ring

/-- Main depth induction: for any `α > log₂ 3`, there exists `γ > 0` such that
`M p d ≤ 2 * (d : ℝ) ^ (-γ)` for all `d ≥ 1`. -/
lemma induction_bound {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (h_super : Real.log 3 / Real.log 2 < 1 / p) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ d : ℕ, 1 ≤ d → M p d ≤ 2 * (d : ℝ) ^ (-γ) := by
  set L := Real.log 3 / Real.log 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL_gt_one : 1 < L := by
    rw [one_lt_div hlog2]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hL_pos : 0 < L := by linarith
  have hLp_lt_one : L * p < 1 :=
    (lt_div_iff₀ hp0).mp (by simpa [one_div] using h_super)
  set θ := (L * p + 1) / 2
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ < 1 := by dsimp only [θ]; linarith
  have h_drift : L < θ * (1 / p) := by
    have h_eq : θ * (1 / p) = L / 2 + 1 / (2 * p) := by
      simp only [θ]
      field_simp [ne_of_gt hp0]
    rw [h_eq]
    have h1 : L / 2 < 1 / (2 * p) := by
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
      linarith
    linarith
  obtain ⟨x, hx0, hx1, h_kap⟩ := exists_neg_kappa hp0 hp1 hθ0 hθ1 h_drift
  -- Choose `d₀ ≥ 4` large enough that `1 - θ - 2 / d₀ > 0`, and `δ * p / 2 > 0`
  set δ := 2 * p ^ 2 * (1 - p) * (1 - Real.cos (Real.pi * (1 / 10) / 2))
  have h_cos_lt_one : Real.cos (Real.pi * (1 / 10) / 2) < 1 := by
    nth_rw 2 [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) (by nlinarith [Real.pi_pos]) (by positivity)
  have hδ0 : 0 < δ := by
    apply mul_pos (mul_pos (mul_pos (by norm_num) (pow_pos hp0 2)) (by linarith))
    linarith
  have h_cos_nonneg : 0 ≤ Real.cos (Real.pi * (1 / 10) / 2) := by
    apply Real.cos_nonneg_of_mem_Icc
    constructor <;> nlinarith [Real.pi_pos]
  have hδ1 : δ < 1 := by
    have h_p2q : 2 * p ^ 2 * (1 - p) < 1 := by nlinarith [sq_nonneg (p - 1 / 2)]
    have h_1mc : 1 - Real.cos (Real.pi * (1 / 10) / 2) ≤ 1 := by linarith
    nlinarith
  -- Choose `d₀ ≥ 4` such that `1 - θ - 2 / d₀ > 0` and `(mgf p x)⁻¹ * exp(d₀ * κ(x)) ≤ p / 2`
  have h_mgf_pos : 0 < mgf p x := by
    unfold mgf
    have : 0 < 1 - (1 - p) * x := by nlinarith
    exact div_pos (mul_pos hp0 hx0) this
  have h_exp_tendsto : Filter.Tendsto (fun n : ℕ => (mgf p x)⁻¹ * Real.exp ((n : ℝ) * kappa p θ L x))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ => (n : ℝ) * kappa p θ L x) Filter.atTop Filter.atBot :=
      Filter.Tendsto.atTop_mul_const_of_neg h_kap tendsto_natCast_atTop_atTop
    have h2 : Filter.Tendsto (fun n : ℕ => Real.exp ((n : ℝ) * kappa p θ L x)) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp h1
    simpa using h2.const_mul (mgf p x)⁻¹
  obtain ⟨N₀, hN₀⟩ := (h_exp_tendsto.eventually (gt_mem_nhds (by positivity : 0 < p / 2))).exists_forall_of_atTop
  obtain ⟨d₀_raw, hd₀_ge⟩ := exists_nat_gt (max 4 (4 / (1 - θ)))
  set d₀ := max d₀_raw N₀
  have hd₀_4 : (4 : ℝ) < d₀ := lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) hd₀_ge) (by exact_mod_cast le_max_left d₀_raw N₀)
  have hd₀_θ : 4 / (1 - θ) < d₀ := lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hd₀_ge) (by exact_mod_cast le_max_left d₀_raw N₀)
  have hd₀_pos : (0 : ℝ) < d₀ := by linarith
  have h_rem_pos : 0 < 1 - θ - 2 / (d₀ : ℝ) := by
    have h2 : 2 / (d₀ : ℝ) < (1 - θ) / 2 := by
      rw [div_lt_div_iff₀ hd₀_pos (by norm_num)]
      rw [div_lt_iff₀ (by linarith)] at hd₀_θ
      linarith
    linarith
  have h_rem_lt_one : 1 - θ - 2 / (d₀ : ℝ) < 1 := by
    have : 0 < 2 / (d₀ : ℝ) := by positivity
    linarith
  -- Choose `γ₁ > 0` such that `(1 - δ * p / 2) * (1 - θ - 2 / d₀) ^ (-γ₁) < 1`
  set c := 1 - δ * p / 2
  have hc0 : 0 < c := by dsimp only [c]; nlinarith
  have hc1 : c < 1 := by dsimp only [c]; nlinarith
  have h_tendsto : Filter.Tendsto (fun g : ℝ => c * (1 - θ - 2 / (d₀ : ℝ)) ^ (-g)) (nhds 0) (nhds c) := by
    have h1 : Filter.Tendsto (fun g : ℝ => (1 - θ - 2 / (d₀ : ℝ)) ^ (-g)) (nhds 0) (nhds 1) := by
      have h_eq : (1 : ℝ) = (1 - θ - 2 / (d₀ : ℝ)) ^ (-(0 : ℝ)) := by simp
      nth_rw 2 [h_eq]
      exact (Real.continuousAt_const_rpow (ne_of_gt h_rem_pos)).comp continuousAt_neg
    simpa using h1.const_mul c
  obtain ⟨γ₁, hγ₁_pos, hγ₁_lt⟩ : ∃ γ₁ : ℝ, 0 < γ₁ ∧ c * (1 - θ - 2 / (d₀ : ℝ)) ^ (-γ₁) < 1 := by
    have h_ev := h_tendsto.eventually (gt_mem_nhds hc1)
    rw [Metric.eventually_nhds_iff] at h_ev
    obtain ⟨r, hr0, hr⟩ := h_ev
    refine ⟨r / 2, by linarith, hr ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
    linarith
  set γ := min γ₁ (Real.log 2 / Real.log (d₀ : ℝ))
  have hlogd₀ : 0 < Real.log (d₀ : ℝ) := Real.log_pos (by linarith)
  have hγ_pos : 0 < γ := lt_min hγ₁_pos (div_pos hlog2 hlogd₀)
  refine ⟨γ, hγ_pos, fun d hd => ?_⟩
  -- For `1 ≤ d ≤ d₀`, `M p d ≤ 1 ≤ 2 * d ^ (-γ)`
  -- For `d > d₀`, we use `M_le_one`? Wait: `M_le_one` only gives `M p d ≤ 1`, NOT `2 * d ^ (-γ)` for large `d`!
  -- Wait: for `d > d₀`, `2 * d ^ (-γ) < 1`, so we MUST use the recurrence `M p d ≤ c * M p (d - H - 2)`!
  -- Let's prove `M p d ≤ 2 * (d : ℝ) ^ (-γ)` by strong induction on `d`.
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases hd_le : d ≤ d₀
    · have hM1 : M p d ≤ 1 := M_le_one hp0 hp1 d
      have h_pow : (1 : ℝ) ≤ 2 * (d : ℝ) ^ (-γ) := by
        have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
        have hd_le_d₀ : (d : ℝ) ≤ d₀ := by exact_mod_cast hd_le
        have h_log_le : γ * Real.log (d : ℝ) ≤ Real.log 2 := by
          have h1 : γ ≤ Real.log 2 / Real.log (d₀ : ℝ) := min_le_right _ _
          have h2 : Real.log (d : ℝ) ≤ Real.log (d₀ : ℝ) := Real.log_le_log hd_pos hd_le_d₀
          have h3 : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd)
          calc γ * Real.log (d : ℝ) ≤ (Real.log 2 / Real.log (d₀ : ℝ)) * Real.log (d : ℝ) :=
                mul_le_mul_of_nonneg_right h1 h3
            _ ≤ (Real.log 2 / Real.log (d₀ : ℝ)) * Real.log (d₀ : ℝ) :=
                mul_le_mul_of_nonneg_left h2 (div_nonneg (le_of_lt hlog2) (le_of_lt hlogd₀))
            _ = Real.log 2 := div_mul_cancel₀ _ (ne_of_gt hlogd₀)
        have h_exp : (d : ℝ) ^ γ ≤ 2 := by
          rw [Real.rpow_def_of_pos hd_pos]
          calc Real.exp (Real.log (d : ℝ) * γ) = Real.exp (γ * Real.log (d : ℝ)) := by ring_nf
            _ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr h_log_le
            _ = 2 := Real.exp_log (by norm_num)
        rw [Real.rpow_neg (le_of_lt hd_pos)]
        have h_rpow_pos : 0 < (d : ℝ) ^ γ := Real.rpow_pos_of_pos hd_pos γ
        rw [← div_eq_mul_inv, one_le_div h_rpow_pos]
        exact h_exp
      linarith
    · -- Inductive step `d > d₀`:
      set H := Nat.floor (θ * (d : ℝ))
      have hd_gt_4 : 4 < d := by
        have : (4 : ℝ) < d := lt_trans hd₀_4 (by exact_mod_cast Nat.lt_of_not_le hd_le)
        exact_mod_cast this
      have hH_le_d : H ≤ d := by
        have h1 : (H : ℝ) ≤ θ * d := Nat.floor_le (by positivity)
        have h2 : θ * (d : ℝ) < d := by nlinarith [show (0 : ℝ) < d by positivity]
        exact_mod_cast le_of_lt (lt_of_le_of_lt h1 h2)
      have h_rem_ge : (1 - θ - 2 / (d₀ : ℝ)) * (d : ℝ) ≤ ((d - H - 2 : ℕ) : ℝ) := by
        have h1 : (H : ℝ) ≤ θ * d := Nat.floor_le (by positivity)
        have hd_pos : (0 : ℝ) < d := by positivity
        have h2 : 2 / (d : ℝ) ≤ 2 / (d₀ : ℝ) := by
          apply div_le_div_of_nonneg_left (by norm_num) hd₀_pos
          exact_mod_cast le_of_not_ge hd_le
        have h_sub_ge : 3 ≤ d - H := by
          have h_le : (H : ℝ) ≤ θ * d := Nat.floor_le (by positivity)
          have h_rem : (1 - θ) * (d : ℝ) > 4 := by
            have hd_gt_d₀ : (d₀ : ℝ) < d := by exact_mod_cast Nat.lt_of_not_le hd_le
            have h4 : 4 < (1 - θ) * (d₀ : ℝ) := by
              rw [div_lt_iff₀ (by linarith)] at hd₀_θ
              linarith
            nlinarith
          have h_d_H : (3 : ℝ) < (d : ℝ) - H := by linarith
          have : (3 : ℕ) < d - H := by exact_mod_cast h_d_H
          omega
        have h_cast : ((d - H - 2 : ℕ) : ℝ) = (d : ℝ) - H - 2 := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub hH_le_d]
          push_cast
          ring
        have h2d : (2 : ℝ) ≤ (2 / (d₀ : ℝ)) * (d : ℝ) := by
          rw [mul_comm, ← mul_div_assoc, le_div_iff₀ hd₀_pos]
          have : (d₀ : ℝ) ≤ d := by exact_mod_cast le_of_not_ge hd_le
          linarith
        linarith
      have h_recurrence : M p d ≤ c * M p (d - H - 2) := by
        unfold M
        apply csSup_le
        · refine ⟨‖phi p d 1‖, 1, by norm_num, rfl⟩
        · rintro r ⟨η, hη, rfl⟩
          by_cases hG : isGood d (1 / 10) η
          · have h_pair := lem_pair hp0 hp1 (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num : (1 / 10 : ℝ) < 1 / 8)
              (by omega : 3 ≤ d) hG
            have h_c : 1 - δ ≤ c := by
              dsimp only [c, δ]
              nlinarith [hδ0, hp1]
            have h_M_mono : M p (d - 2) ≤ M p (d - H - 2) := by
              have h_le : d - H - 2 ≤ d - 2 := by omega
              clear h_pair h_c h_rem_ge hd_le hd_gt_4 hH_le_d
              generalize d - H - 2 = a at h_le ⊢
              generalize d - 2 = b at h_le ⊢
              induction h_le with
              | refl => exact le_rfl
              | step _ ih_m => exact le_trans (M_succ_le hp0 hp1 _) ih_m
            have h_M_nonneg : 0 ≤ M p (d - 2) := M_nonneg hp0 hp1 (d - 2)
            calc ‖phi p d η‖ ≤ (1 - δ) * M p (d - 2) := h_pair
              _ ≤ c * M p (d - 2) := mul_le_mul_of_nonneg_right h_c h_M_nonneg
              _ ≤ c * M p (d - H - 2) := mul_le_mul_of_nonneg_left h_M_mono (le_of_lt hc0)
          · -- Bad start `η ∈ B̃_d(1/10)`:
            have h_sub_ge : 3 ≤ d - H := by
              have h1 : (H : ℝ) ≤ θ * d := Nat.floor_le (by positivity)
              have hd_gt_d₀ : (d₀ : ℝ) < d := by exact_mod_cast Nat.lt_of_not_le hd_le
              have h4 : 4 < (1 - θ) * (d₀ : ℝ) := by
                rw [div_lt_iff₀ (by linarith only [hθ1])] at hd₀_θ
                linarith only [hd₀_θ]
              have h_rem : 4 < (1 - θ) * (d : ℝ) := by nlinarith only [h4, hd_gt_d₀, hθ1]
              have h_d_H : (3 : ℝ) < (d : ℝ) - H := by linarith only [h1, h_rem]
              have : (3 : ℕ) < d - H := by exact_mod_cast h_d_H
              omega
            have h_phi := phi_horizon_bound hp0 hp1 H d (by omega) η hη
            have h_gp := goodProb_ge_of_not_isGood hp0 hp1 (by omega : H + 2 ≤ d) hη hG
            have h_cher := tailProb_chernoff hp0 hp1 hx0 hx1 H ⌊(Real.log 3 / Real.log 2) * d⌋₊
            have h_mgf_pos : 0 < mgf p x := by
              unfold mgf
              have h_den : 0 < 1 - (1 - p) * x := by nlinarith only [hp0, hp1, hx0, hx1]
              exact div_pos (mul_pos hp0 hx0) h_den
            have h_mgf_lt_one : mgf p x < 1 := by
              unfold mgf
              have h_den : 0 < 1 - (1 - p) * x := by nlinarith only [hp0, hp1, hx0, hx1]
              rw [div_lt_one h_den]
              nlinarith only [hp0, hp1, hx0, hx1]
            have h_x_pow : x ^ (-(⌊(Real.log 3 / Real.log 2) * d⌋₊ : ℝ)) ≤ x ^ (-(L * (d : ℝ))) := by
              apply Real.rpow_le_rpow_of_exponent_ge hx0 (le_of_lt hx1)
              have hL_nonneg : 0 ≤ L * (d : ℝ) := by
                have : 0 ≤ L := div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_nonneg (by norm_num))
                positivity
              have h_fl : (⌊(Real.log 3 / Real.log 2) * d⌋₊ : ℝ) ≤ L * (d : ℝ) := by
                simpa [L] using Nat.floor_le hL_nonneg
              linarith only [h_fl]
            have h_mgf_pow : (mgf p x) ^ H ≤ (mgf p x) ^ (θ * (d : ℝ) - 1) := by
              rw [← Real.rpow_natCast (mgf p x) H]
              apply Real.rpow_le_rpow_of_exponent_ge h_mgf_pos (le_of_lt h_mgf_lt_one)
              have h_lt : θ * (d : ℝ) < (H : ℝ) + 1 := Nat.lt_floor_add_one _
              linarith only [h_lt]
            have h_tail_lt : tailProb p H ⌊(Real.log 3 / Real.log 2) * d⌋₊ < p / 2 := by
              have h_mul : x ^ (-(⌊(Real.log 3 / Real.log 2) * d⌋₊ : ℝ)) * (mgf p x) ^ H ≤
                  x ^ (-(L * (d : ℝ))) * (mgf p x) ^ (θ * (d : ℝ) - 1) :=
                mul_le_mul h_x_pow h_mgf_pow (by positivity) (by positivity)
              have h_exp_eq : x ^ (-(L * (d : ℝ))) * (mgf p x) ^ (θ * (d : ℝ) - 1) =
                  (mgf p x)⁻¹ * Real.exp ((d : ℝ) * kappa p θ L x) := by
                rw [Real.rpow_def_of_pos hx0, Real.rpow_def_of_pos h_mgf_pos]
                have h_sub1 : Real.log (mgf p x) * (θ * (d : ℝ) - 1) =
                    -Real.log (mgf p x) + Real.log (mgf p x) * (θ * (d : ℝ)) := by ring
                rw [h_sub1, Real.exp_add, Real.exp_neg, Real.exp_log h_mgf_pos]
                unfold kappa
                rw [mul_left_comm, ← Real.exp_add]
                ring_nf
              have h_bound := hN₀ d (by omega)
              have h_cher' : tailProb p H ⌊(Real.log 3 / Real.log 2) * d⌋₊ ≤
                  x ^ (-(⌊(Real.log 3 / Real.log 2) * d⌋₊ : ℝ)) * (mgf p x) ^ H := by
                simpa [mgf] using h_cher
              linarith only [h_cher', h_mul, h_exp_eq, h_bound]
            have h_one_half : (1 / 2 : ℝ) ≤ 1 - tailProb p H ⌊(Real.log 3 / Real.log 2) * d⌋₊ := by
              linarith only [hp1, h_tail_lt]
            have h_gp_ge : p / 2 ≤ goodProb p d H η := by
              calc p / 2 = p * (1 / 2) := by ring
                _ ≤ p * (1 - tailProb p H ⌊(Real.log 3 / Real.log 2) * d⌋₊) :=
                    mul_le_mul_of_nonneg_left h_one_half (le_of_lt hp0)
                _ ≤ goodProb p d H η := h_gp
            have h_c_ge : 1 - δ * goodProb p d H η ≤ c := by
              dsimp only [c]
              have : δ * (p / 2) ≤ δ * goodProb p d H η :=
                mul_le_mul_of_nonneg_left h_gp_ge (le_of_lt hδ0)
              linarith only [this]
            have h_M_nonneg : 0 ≤ M p (d - H - 2) := M_nonneg hp0 hp1 (d - H - 2)
            change ‖phi p d η‖ ≤ (1 - δ * goodProb p d H η) * M p (d - H - 2) at h_phi
            calc ‖phi p d η‖ ≤ (1 - δ * goodProb p d H η) * M p (d - H - 2) := h_phi
              _ ≤ c * M p (d - H - 2) := mul_le_mul_of_nonneg_right h_c_ge h_M_nonneg
      have h_ih : M p (d - H - 2) ≤ 2 * ((d - H - 2 : ℕ) : ℝ) ^ (-γ) := by
        apply ih (d - H - 2)
        · omega
        · have : (0 : ℝ) < ((d - H - 2 : ℕ) : ℝ) := by
            have hd_pos : (0 : ℝ) < d := by positivity
            linarith only [h_rem_ge, mul_pos h_rem_pos hd_pos]
          exact_mod_cast this
      have hd_pos : (0 : ℝ) < d := by positivity
      have h_rpow_le : ((d - H - 2 : ℕ) : ℝ) ^ (-γ) ≤ (1 - θ - 2 / (d₀ : ℝ)) ^ (-γ) * (d : ℝ) ^ (-γ) := by
        rw [← Real.mul_rpow (le_of_lt h_rem_pos) (le_of_lt hd_pos)]
        exact Real.rpow_le_rpow_of_nonpos (mul_pos h_rem_pos hd_pos) h_rem_ge (by linarith)
      have h_c_rpow : c * (1 - θ - 2 / (d₀ : ℝ)) ^ (-γ) ≤ 1 := by
        have h1 : (1 - θ - 2 / (d₀ : ℝ)) ^ (-γ) ≤ (1 - θ - 2 / (d₀ : ℝ)) ^ (-γ₁) := by
          apply Real.rpow_le_rpow_of_exponent_ge h_rem_pos (le_of_lt h_rem_lt_one)
          linarith [min_le_left γ₁ (Real.log 2 / Real.log (d₀ : ℝ))]
        have h2 : c * (1 - θ - 2 / (d₀ : ℝ)) ^ (-γ) ≤ c * (1 - θ - 2 / (d₀ : ℝ)) ^ (-γ₁) :=
          mul_le_mul_of_nonneg_left h1 (le_of_lt hc0)
        linarith
      calc M p d ≤ c * M p (d - H - 2) := h_recurrence
        _ ≤ c * (2 * ((d - H - 2 : ℕ) : ℝ) ^ (-γ)) := mul_le_mul_of_nonneg_left h_ih (le_of_lt hc0)
        _ ≤ c * (2 * ((1 - θ - 2 / (d₀ : ℝ)) ^ (-γ) * (d : ℝ) ^ (-γ))) := by
            apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_rpow_le (by norm_num)) (le_of_lt hc0)
        _ = 2 * (c * (1 - θ - 2 / (d₀ : ℝ)) ^ (-γ)) * (d : ℝ) ^ (-γ) := by ring
        _ ≤ 2 * 1 * (d : ℝ) ^ (-γ) := by
            apply mul_le_mul_of_nonneg_right
            · exact mul_le_mul_of_nonneg_left h_c_rpow (by norm_num)
            · exact Real.rpow_nonneg (le_of_lt hd_pos) (-γ)
        _ = 2 * (d : ℝ) ^ (-γ) := by ring

end SyracuseFourier
