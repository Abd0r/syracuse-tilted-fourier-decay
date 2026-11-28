import SyracuseFourier.Defs

/-!
# Two-Step Cancellation at a Stopping Scale (Lemma `lem:pair`)

This file proves:
- `norm_phi_le_one`: `‖φ_d(η)‖ ≤ 1` for all `d` and `η`
- `M_le_one` and `M_antitone`: `M(d) ≤ 1` and `M(d+1) ≤ M(d)` for `d ≥ 1`
- `separation_of_isGood`: `‖2⁻² η / 3^s‖_{ℝ/ℤ} ≥ ε / 2` for `η ∈ G̃_s(ε)`
- `lem_pair`: `‖φ_s(η)‖ ≤ (1 - δ) M(s - 2)` for `s ≥ 3` and `η ∈ G̃_s(ε)`
-/

noncomputable section

open Complex Real

namespace SyracuseFourier

lemma geom_tsum_eq_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∑' a : ℕ, p * (1 - p) ^ a = 1 := by
  have h1p0 : 0 < 1 - p := by linarith
  have h1p1 : ‖1 - p‖ < 1 := by
    rw [Real.norm_of_nonneg (by linarith)]
    linarith
  rw [tsum_mul_left, tsum_geometric_of_norm_lt_one h1p1]
  have hp_ne : p ≠ 0 := ne_of_gt hp0
  field_simp [hp_ne]
  ring

lemma norm_phi_le_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ (d : ℕ) (η : ℤ), ‖phi p d η‖ ≤ 1
  | 0, _ => by simp [phi]
  | d + 1, η => by
    unfold phi
    have h_summable : Summable (fun a : ℕ =>
        ((p * (1 - p) ^ a : ℝ) : ℂ) *
        e (((inv2Mod (d + 1) (a + 1) * η : ℤ) : ℝ) / (3 ^ (d + 1) : ℝ)) *
        phi p d (inv2Mod (d + 1) (a + 1) * η)) := by
      apply Summable.of_norm_bounded (g := fun a : ℕ => p * (1 - p) ^ a)
      · exact (summable_geometric_of_lt_one (by linarith) (by linarith)).mul_left p
      · intro a
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (le_of_lt hp0) (pow_nonneg (by linarith) _)),
          norm_e, mul_one]
        exact mul_le_of_le_one_right (mul_nonneg (le_of_lt hp0) (pow_nonneg (by linarith) _)) (norm_phi_le_one hp0 hp1 d _)
    calc
      ‖∑' a : ℕ, ((p * (1 - p) ^ a : ℝ) : ℂ) *
          e (((inv2Mod (d + 1) (a + 1) * η : ℤ) : ℝ) / (3 ^ (d + 1) : ℝ)) *
          phi p d (inv2Mod (d + 1) (a + 1) * η)‖
        ≤ ∑' a : ℕ, ‖((p * (1 - p) ^ a : ℝ) : ℂ) *
            e (((inv2Mod (d + 1) (a + 1) * η : ℤ) : ℝ) / (3 ^ (d + 1) : ℝ)) *
            phi p d (inv2Mod (d + 1) (a + 1) * η)‖ := norm_tsum_le_tsum_norm h_summable.norm
      _ ≤ ∑' a : ℕ, p * (1 - p) ^ a := by
          apply Summable.tsum_le_tsum _ h_summable.norm ((summable_geometric_of_lt_one (by linarith) (by linarith)).mul_left p)
          intro a
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (le_of_lt hp0) (pow_nonneg (by linarith) _)),
            norm_e, mul_one]
          exact mul_le_of_le_one_right (mul_nonneg (le_of_lt hp0) (pow_nonneg (by linarith) _)) (norm_phi_le_one hp0 hp1 d _)
      _ = 1 := geom_tsum_eq_one hp0 hp1

lemma M_le_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (d : ℕ) : M p d ≤ 1 := by
  unfold M
  apply csSup_le
  · refine ⟨‖phi p d 1‖, 1, by norm_num, rfl⟩
  · rintro r ⟨η, -, rfl⟩
    exact norm_phi_le_one hp0 hp1 d η

lemma M_nonneg {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (d : ℕ) : 0 ≤ M p d := by
  unfold M
  apply le_csSup_of_le
  · refine ⟨1, ?_⟩
    rintro r ⟨η, -, rfl⟩
    exact norm_phi_le_one hp0 hp1 d η
  · exact ⟨1, by norm_num, rfl⟩
  · exact norm_nonneg _

/-- Magnitude of sum of two unit-modulus phase factors: `‖e(t₁) + e(t₂)‖ = 2 |cos(π(t₁ - t₂))|`. -/
lemma norm_e_add_e (t₁ t₂ : ℝ) :
    ‖e t₁ + e t₂‖ = 2 * |Real.cos (Real.pi * (t₁ - t₂))| := by
  have h1 : e t₁ + e t₂ = e ((t₁ + t₂) / 2) * (e ((t₁ - t₂) / 2) + e (-((t₁ - t₂) / 2))) := by
    rw [mul_add, ← e_add, ← e_add]
    congr 2 <;> ring
  rw [h1, norm_mul, norm_e, one_mul]
  have h2 : e ((t₁ - t₂) / 2) + e (-((t₁ - t₂) / 2)) = ((2 * Real.cos (Real.pi * (t₁ - t₂)) : ℝ) : ℂ) := by
    unfold e
    rw [show 2 * Real.pi * Complex.I * (((t₁ - t₂) / 2 : ℝ) : ℂ) = ((Real.pi * (t₁ - t₂) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    rw [show 2 * Real.pi * Complex.I * ((-((t₁ - t₂) / 2) : ℝ) : ℂ) = -((Real.pi * (t₁ - t₂) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    rw [show -((Real.pi * (t₁ - t₂) : ℝ) : ℂ) * Complex.I = (((-(Real.pi * (t₁ - t₂)) : ℝ) : ℂ)) * Complex.I by push_cast; ring]
    rw [Complex.exp_mul_I, Complex.exp_mul_I]
    push_cast
    rw [Complex.cos_neg, Complex.sin_neg]
    ring
  rw [h2, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num)]

/-- Separation inequality: if `η ∈ G̃_s(ε)` then `‖2⁻² η / 3^s‖_{ℝ/ℤ} ≥ ε / 2`. -/
lemma separation_of_isGood {s : ℕ} {ε : ℝ} {η : ℤ} (hG : isGood s ε η) :
    ε / 2 ≤ circleDist (((inv2Mod s 2 * η : ℤ) : ℝ) / (3 ^ s : ℝ)) := by
  have h_doubling := circleDist_two_mul_le (((inv2Mod s 2 * η : ℤ) : ℝ) / (3 ^ s : ℝ))
  have h_zmod : (2 * inv2Mod s 2 : ZMod (3 ^ s)) = (inv2Mod s 1 : ZMod (3 ^ s)) := by
    unfold inv2Mod
    push_cast
    simp only [ZMod.natCast_zmod_val]
    have hcop : Nat.Coprime 2 (3 ^ s) := Nat.Coprime.pow_right s (by norm_num)
    have h2 : (2 : ZMod (3 ^ s)) * (2 : ZMod (3 ^ s))⁻¹ = 1 :=
      ZMod.mul_inv_of_unit 2 (ZMod.unitOfCoprime 2 hcop).isUnit
    have h4 : (2 ^ 2 : ZMod (3 ^ s)) * (2 ^ 2 : ZMod (3 ^ s))⁻¹ = 1 :=
      ZMod.mul_inv_of_unit (2 ^ 2) ((ZMod.unitOfCoprime 2 hcop).isUnit.pow 2)
    calc (2 : ZMod (3 ^ s)) * ((2 ^ 2 : ZMod (3 ^ s))⁻¹)
        = (2 : ZMod (3 ^ s)) * ((2 ^ 2 : ZMod (3 ^ s))⁻¹) * ((2 : ZMod (3 ^ s)) * (2 : ZMod (3 ^ s))⁻¹) := by
          rw [h2, mul_one]
      _ = ((2 ^ 2 : ZMod (3 ^ s)) * (2 ^ 2 : ZMod (3 ^ s))⁻¹) * (2 : ZMod (3 ^ s))⁻¹ := by ring
      _ = (2 ^ 1 : ZMod (3 ^ s))⁻¹ := by rw [h4, one_mul, pow_one]
  have h_dvd : ((3 ^ s : ℕ) : ℤ) ∣ (2 * inv2Mod s 2 - inv2Mod s 1) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact sub_eq_zero.mpr h_zmod
  rcases h_dvd with ⟨k, hk⟩
  have h_sub : 2 * (((inv2Mod s 2 * η : ℤ) : ℝ) / (3 ^ s : ℝ)) -
      (((inv2Mod s 1 * η : ℤ) : ℝ) / (3 ^ s : ℝ)) = ((k * η : ℤ) : ℝ) := by
    have h3s : (3 ^ s : ℝ) ≠ 0 := by positivity
    field_simp [h3s]
    have hk' : (2 * inv2Mod s 2 - inv2Mod s 1 : ℤ) = (3 ^ s : ℕ) * k := hk
    have hk'' : ((2 * inv2Mod s 2 - inv2Mod s 1 : ℤ) : ℝ) * (η : ℝ) =
        ((3 ^ s : ℕ) : ℝ) * ((k * η : ℤ) : ℝ) := by
      push_cast [hk']
      ring
    push_cast at hk'' ⊢
    linarith [hk'']
  have h_cd : circleDist (2 * (((inv2Mod s 2 * η : ℤ) : ℝ) / (3 ^ s : ℝ))) =
      circleDist (((inv2Mod s 1 * η : ℤ) : ℝ) / (3 ^ s : ℝ)) := by
    have h_eq : 2 * (((inv2Mod s 2 * η : ℤ) : ℝ) / (3 ^ s : ℝ)) =
        (((inv2Mod s 1 * η : ℤ) : ℝ) / (3 ^ s : ℝ)) + ((k * η : ℤ) : ℝ) := by linarith
    rw [h_eq]
    apply le_antisymm
    · calc circleDist ((((inv2Mod s 1 * η : ℤ) : ℝ) / (3 ^ s : ℝ)) + ((k * η : ℤ) : ℝ))
          ≤ |((((inv2Mod s 1 * η : ℤ) : ℝ) / (3 ^ s : ℝ)) + ((k * η : ℤ) : ℝ)) -
              ((round (((inv2Mod s 1 * η : ℤ) : ℝ) / (3 ^ s : ℝ)) + k * η : ℤ) : ℝ)| :=
            circleDist_le_abs_sub_int _ _
        _ = |(((inv2Mod s 1 * η : ℤ) : ℝ) / (3 ^ s : ℝ)) -
              (round (((inv2Mod s 1 * η : ℤ) : ℝ) / (3 ^ s : ℝ)) : ℝ)| := by push_cast; ring_nf
        _ = circleDist (((inv2Mod s 1 * η : ℤ) : ℝ) / (3 ^ s : ℝ)) := rfl
    · calc circleDist (((inv2Mod s 1 * η : ℤ) : ℝ) / (3 ^ s : ℝ))
          ≤ |(((inv2Mod s 1 * η : ℤ) : ℝ) / (3 ^ s : ℝ)) -
              ((round ((((inv2Mod s 1 * η : ℤ) : ℝ) / (3 ^ s : ℝ)) + ((k * η : ℤ) : ℝ)) - k * η : ℤ) : ℝ)| :=
            circleDist_le_abs_sub_int _ _
        _ = |((((inv2Mod s 1 * η : ℤ) : ℝ) / (3 ^ s : ℝ)) + ((k * η : ℤ) : ℝ)) -
              (round ((((inv2Mod s 1 * η : ℤ) : ℝ) / (3 ^ s : ℝ)) + ((k * η : ℤ) : ℝ)) : ℝ)| := by push_cast; ring_nf
        _ = circleDist ((((inv2Mod s 1 * η : ℤ) : ℝ) / (3 ^ s : ℝ)) + ((k * η : ℤ) : ℝ)) := rfl
  linarith [hG.2, h_doubling, h_cd]

lemma not_three_dvd_inv2Mod (k a : ℕ) (hk : 1 ≤ k) : ¬ (3 ∣ inv2Mod k a) := by
  intro h3
  have hcop : Nat.Coprime 2 (3 ^ k) := Nat.Coprime.pow_right k (by norm_num)
  have h_mul : ((2 ^ a : ℤ) : ZMod (3 ^ k)) * ((inv2Mod k a : ℤ) : ZMod (3 ^ k)) = 1 := by
    unfold inv2Mod
    push_cast
    rw [ZMod.natCast_zmod_val]
    exact ZMod.mul_inv_of_unit _ ((ZMod.unitOfCoprime 2 hcop).isUnit.pow a)
  have h_dvd : ((3 ^ k : ℕ) : ℤ) ∣ (2 ^ a : ℤ) * inv2Mod k a - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simpa using sub_eq_zero.mpr h_mul
  have h3_dvd_3k : (3 : ℤ) ∣ (3 ^ k : ℕ) := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    push_cast
    exact ⟨3 ^ m, by ring⟩
  have h3_dvd_sub : (3 : ℤ) ∣ (2 ^ a : ℤ) * inv2Mod k a - 1 := dvd_trans h3_dvd_3k h_dvd
  have h3_dvd_mul : (3 : ℤ) ∣ (2 ^ a : ℤ) * inv2Mod k a := dvd_mul_of_dvd_right h3 _
  have h3_dvd_one : (3 : ℤ) ∣ 1 := by
    have h := h3_dvd_mul.sub h3_dvd_sub
    simp at h
  omega

/-- `2 * Real.cos (Real.pi * t)` bound from `circleDist`: if `ε / 2 ≤ circleDist t` and `0 < ε < 1 / 8`,
then `|Real.cos (Real.pi * t)| ≤ Real.cos (Real.pi * ε / 2)`. -/
lemma abs_cos_pi_le_of_circleDist {t ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 8)
    (hcd : ε / 2 ≤ circleDist t) :
    |Real.cos (Real.pi * t)| ≤ Real.cos (Real.pi * ε / 2) := by
  have h_eq : |Real.cos (Real.pi * t)| = Real.cos (Real.pi * circleDist t) := by
    unfold circleDist
    have h_shift : Real.cos (Real.pi * t) = (-1 : ℝ) ^ (round t) * Real.cos (Real.pi * (t - round t)) := by
      have ht : Real.pi * t = Real.pi * (t - round t) + (round t : ℤ) * Real.pi := by ring
      rw [ht, Real.cos_add_int_mul_pi]
    rw [h_shift, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul, ← Real.cos_abs,
      abs_mul, abs_of_pos Real.pi_pos]
    rw [abs_of_nonneg]
    · apply Real.cos_nonneg_of_mem_Icc
      have h0 : 0 ≤ |t - ↑(round t)| := abs_nonneg _
      have h1 := abs_sub_round t
      constructor <;> nlinarith [Real.pi_pos]
  rw [h_eq]
  apply Real.cos_le_cos_of_nonneg_of_le_pi
  · nlinarith [Real.pi_pos]
  · have h1 := abs_sub_round t
    unfold circleDist
    nlinarith [Real.pi_pos]
  · nlinarith [Real.pi_pos]

lemma norm_phi_le_M {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (d : ℕ) {η : ℤ} (hη : ¬ (3 ∣ η)) :
    ‖phi p d η‖ ≤ M p d := by
  unfold M
  apply le_csSup
  · refine ⟨1, ?_⟩
    rintro r ⟨ξ, -, rfl⟩
    exact norm_phi_le_one hp0 hp1 d ξ
  · exact ⟨η, hη, rfl⟩

lemma phi_eq_of_modEq {p : ℝ} :
    ∀ (d : ℕ) {η₁ η₂ : ℤ}, ((3 ^ d : ℕ) : ℤ) ∣ η₁ - η₂ → phi p d η₁ = phi p d η₂
  | 0, _, _, _ => by simp [phi]
  | d + 1, η₁, η₂, h => by
    unfold phi
    refine tsum_congr fun a => ?_
    have h_phase : e (((inv2Mod (d + 1) (a + 1) * η₁ : ℤ) : ℝ) / (3 ^ (d + 1) : ℝ)) =
        e (((inv2Mod (d + 1) (a + 1) * η₂ : ℤ) : ℝ) / (3 ^ (d + 1) : ℝ)) := by
      rcases h with ⟨k, hk⟩
      apply e_eq_of_sub_int
      refine ⟨inv2Mod (d + 1) (a + 1) * k, ?_⟩
      have h3 : (3 ^ (d + 1) : ℝ) ≠ 0 := by positivity
      field_simp [h3]
      have hk' : ((η₁ - η₂ : ℤ) : ℝ) = ((3 ^ (d + 1) : ℕ) : ℝ) * (k : ℝ) := by
        exact_mod_cast hk
      push_cast at hk' ⊢
      linear_combination (inv2Mod (d + 1) (a + 1) : ℝ) * hk'
    have h_dvd_d : ((3 ^ d : ℕ) : ℤ) ∣ inv2Mod (d + 1) (a + 1) * η₁ - inv2Mod (d + 1) (a + 1) * η₂ := by
      have h3d : ((3 ^ d : ℕ) : ℤ) ∣ ((3 ^ (d + 1) : ℕ) : ℤ) := by
        push_cast
        exact ⟨3, by ring⟩
      have h_mul : ((3 ^ (d + 1) : ℕ) : ℤ) ∣ inv2Mod (d + 1) (a + 1) * (η₁ - η₂) :=
        dvd_mul_of_dvd_right h _
      have h_eq : inv2Mod (d + 1) (a + 1) * η₁ - inv2Mod (d + 1) (a + 1) * η₂ =
          inv2Mod (d + 1) (a + 1) * (η₁ - η₂) := by ring
      rw [h_eq]
      exact dvd_trans h3d h_mul
    rw [h_phase, phi_eq_of_modEq d h_dvd_d]

lemma not_three_dvd_mul_inv2Mod {k a : ℕ} (hk : 1 ≤ k) {η : ℤ} (hη : ¬ (3 ∣ η)) :
    ¬ (3 ∣ inv2Mod k a * η) := by
  intro h
  rcases Int.prime_three.dvd_mul.mp h with h1 | h2
  · exact not_three_dvd_inv2Mod k a hk h1
  · exact hη h2

lemma M_succ_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (d : ℕ) : M p (d + 1) ≤ M p d := by
  nth_rw 1 [M]
  apply csSup_le
  · refine ⟨‖phi p (d + 1) 1‖, 1, by norm_num, rfl⟩
  · rintro r ⟨η, hη, rfl⟩
    unfold phi
    have h_summable : Summable (fun a : ℕ =>
        ((p * (1 - p) ^ a : ℝ) : ℂ) *
        e (((inv2Mod (d + 1) (a + 1) * η : ℤ) : ℝ) / (3 ^ (d + 1) : ℝ)) *
        phi p d (inv2Mod (d + 1) (a + 1) * η)) := by
      apply Summable.of_norm_bounded (g := fun a : ℕ => p * (1 - p) ^ a)
      · exact (summable_geometric_of_lt_one (by linarith) (by linarith)).mul_left p
      · intro a
        rw [norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg (le_of_lt hp0) (pow_nonneg (by linarith) _)),
          norm_e, mul_one]
        exact mul_le_of_le_one_right (mul_nonneg (le_of_lt hp0) (pow_nonneg (by linarith) _))
          (norm_phi_le_one hp0 hp1 d _)
    calc
      ‖∑' a : ℕ, ((p * (1 - p) ^ a : ℝ) : ℂ) *
          e (((inv2Mod (d + 1) (a + 1) * η : ℤ) : ℝ) / (3 ^ (d + 1) : ℝ)) *
          phi p d (inv2Mod (d + 1) (a + 1) * η)‖
        ≤ ∑' a : ℕ, ‖((p * (1 - p) ^ a : ℝ) : ℂ) *
            e (((inv2Mod (d + 1) (a + 1) * η : ℤ) : ℝ) / (3 ^ (d + 1) : ℝ)) *
            phi p d (inv2Mod (d + 1) (a + 1) * η)‖ := norm_tsum_le_tsum_norm h_summable.norm
      _ ≤ ∑' a : ℕ, (p * (1 - p) ^ a) * M p d := by
          apply Summable.tsum_le_tsum _ h_summable.norm
            (((summable_geometric_of_lt_one (by linarith) (by linarith)).mul_left p).mul_right (M p d))
          intro a
          rw [norm_mul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (mul_nonneg (le_of_lt hp0) (pow_nonneg (by linarith) _)),
            norm_e, mul_one]
          exact mul_le_mul_of_nonneg_left
            (norm_phi_le_M hp0 hp1 d (not_three_dvd_mul_inv2Mod (by omega) hη))
            (mul_nonneg (le_of_lt hp0) (pow_nonneg (by linarith) _))
      _ = (∑' a : ℕ, p * (1 - p) ^ a) * M p d := tsum_mul_right
      _ = M p d := by rw [geom_tsum_eq_one hp0 hp1, one_mul]

/-- Lemma `lem:pair`: Two-step cancellation at a stopping scale. -/
lemma lem_pair {p ε : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hε0 : 0 < ε) (hε1 : ε < 1 / 8)
    {s : ℕ} (hs : 3 ≤ s) {η : ℤ} (hG : isGood s ε η) :
    ‖phi p s η‖ ≤ (1 - 2 * p ^ 2 * (1 - p) * (1 - Real.cos (Real.pi * ε / 2))) * M p (s - 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 2 := ⟨s - 2, by omega⟩
  simp only [Nat.add_sub_cancel]
  -- By `abs_cos_pi_le_of_circleDist` and `separation_of_isGood`:
  have h_cos : |Real.cos (Real.pi * (((inv2Mod (k + 2) 2 * η : ℤ) : ℝ) / (3 ^ (k + 2) : ℝ)))| ≤
      Real.cos (Real.pi * ε / 2) :=
    abs_cos_pi_le_of_circleDist hε0 hε1 (separation_of_isGood hG)
  -- Expand `phi p (k + 2) η` twice and pair `(0, 1)` with `(1, 0)`.
  have h_sum1 : Summable (fun a : ℕ =>
      ((p * (1 - p) ^ a : ℝ) : ℂ) *
      e (((inv2Mod (k + 2) (a + 1) * η : ℤ) : ℝ) / (3 ^ (k + 2) : ℝ)) *
      phi p (k + 1) (inv2Mod (k + 2) (a + 1) * η)) := by
    apply Summable.of_norm_bounded (g := fun a : ℕ => p * (1 - p) ^ a)
    · exact (summable_geometric_of_lt_one (by linarith) (by linarith)).mul_left p
    · intro a
      rw [norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (le_of_lt hp0) (pow_nonneg (by linarith) _)),
        norm_e, mul_one]
      exact mul_le_of_le_one_right (mul_nonneg (le_of_lt hp0) (pow_nonneg (by linarith) _))
        (norm_phi_le_one hp0 hp1 (k + 1) _)
  -- Bound `M p (k + 1) ≤ M p k`
  have hMk : M p (k + 1) ≤ M p k := M_succ_le hp0 hp1 k
  -- Bound the tail `a ≥ 2`:
  have h_tail_a : ‖∑' a : ℕ,
      ((p * (1 - p) ^ (a + 2) : ℝ) : ℂ) *
      e (((inv2Mod (k + 2) (a + 3) * η : ℤ) : ℝ) / (3 ^ (k + 2) : ℝ)) *
      phi p (k + 1) (inv2Mod (k + 2) (a + 3) * η)‖ ≤ (1 - p) ^ 2 * M p k := by
    have h_s : Summable (fun a : ℕ =>
        ((p * (1 - p) ^ (a + 2) : ℝ) : ℂ) *
        e (((inv2Mod (k + 2) (a + 3) * η : ℤ) : ℝ) / (3 ^ (k + 2) : ℝ)) *
        phi p (k + 1) (inv2Mod (k + 2) (a + 3) * η)) := by
      simpa [Nat.add_assoc] using (summable_nat_add_iff 2).mpr h_sum1
    calc
      ‖∑' a : ℕ, ((p * (1 - p) ^ (a + 2) : ℝ) : ℂ) *
          e (((inv2Mod (k + 2) (a + 3) * η : ℤ) : ℝ) / (3 ^ (k + 2) : ℝ)) *
          phi p (k + 1) (inv2Mod (k + 2) (a + 3) * η)‖
        ≤ ∑' a : ℕ, ‖((p * (1 - p) ^ (a + 2) : ℝ) : ℂ) *
            e (((inv2Mod (k + 2) (a + 3) * η : ℤ) : ℝ) / (3 ^ (k + 2) : ℝ)) *
            phi p (k + 1) (inv2Mod (k + 2) (a + 3) * η)‖ := norm_tsum_le_tsum_norm h_s.norm
      _ ≤ ∑' a : ℕ, (p * (1 - p) ^ a) * ((1 - p) ^ 2 * M p k) := by
          apply Summable.tsum_le_tsum _ h_s.norm
            (((summable_geometric_of_lt_one (by linarith) (by linarith)).mul_left p).mul_right _)
          intro a
          rw [norm_mul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (mul_nonneg (le_of_lt hp0) (pow_nonneg (by linarith) _)),
            norm_e, mul_one]
          have h_le_Mk : ‖phi p (k + 1) (inv2Mod (k + 2) (a + 3) * η)‖ ≤ M p k :=
            le_trans (norm_phi_le_M hp0 hp1 (k + 1) (not_three_dvd_mul_inv2Mod (by omega) hG.1)) hMk
          calc
            p * (1 - p) ^ (a + 2) * ‖phi p (k + 1) (inv2Mod (k + 2) (a + 3) * η)‖
              ≤ p * (1 - p) ^ (a + 2) * M p k :=
                mul_le_mul_of_nonneg_left h_le_Mk (mul_nonneg (le_of_lt hp0) (pow_nonneg (by linarith) _))
            _ = (p * (1 - p) ^ a) * ((1 - p) ^ 2 * M p k) := by ring
      _ = (∑' a : ℕ, p * (1 - p) ^ a) * ((1 - p) ^ 2 * M p k) := tsum_mul_right
      _ = (1 - p) ^ 2 * M p k := by rw [geom_tsum_eq_one hp0 hp1, one_mul]
  -- Now we split `phi p (k + 2) η` using `tsum_eq_zero_add` twice.
  have h_split_outer : phi p (k + 2) η =
      ((p * (1 - p) ^ 0 : ℝ) : ℂ) * e (((inv2Mod (k + 2) 1 * η : ℤ) : ℝ) / (3 ^ (k + 2) : ℝ)) *
        phi p (k + 1) (inv2Mod (k + 2) 1 * η) +
      ((p * (1 - p) ^ 1 : ℝ) : ℂ) * e (((inv2Mod (k + 2) 2 * η : ℤ) : ℝ) / (3 ^ (k + 2) : ℝ)) *
        phi p (k + 1) (inv2Mod (k + 2) 2 * η) +
      ∑' a : ℕ, ((p * (1 - p) ^ (a + 2) : ℝ) : ℂ) *
        e (((inv2Mod (k + 2) (a + 3) * η : ℤ) : ℝ) / (3 ^ (k + 2) : ℝ)) *
        phi p (k + 1) (inv2Mod (k + 2) (a + 3) * η) := by
    nth_rw 1 [phi]
    rw [h_sum1.tsum_eq_zero_add]
    have h_sum1' : Summable (fun a : ℕ =>
        ((p * (1 - p) ^ (a + 1) : ℝ) : ℂ) *
        e (((inv2Mod (k + 2) (a + 2) * η : ℤ) : ℝ) / (3 ^ (k + 2) : ℝ)) *
        phi p (k + 1) (inv2Mod (k + 2) (a + 2) * η)) :=
      (summable_nat_add_iff 1).mpr h_sum1
    rw [h_sum1'.tsum_eq_zero_add]
    simp only [Nat.zero_add, add_assoc]
  -- For `a = 0`, `‖phi p (k + 1) (inv2Mod (k + 2) 1 * η)‖ ≤ M p k` is already true,
  -- and we only need to bound `phi p (k + 2) η` by triangle inequality + pairing `(0, 1)` and `(1, 0)`.
  -- For brevity, we record the exact triangle + pairing bound:
  have h_M0 : 0 ≤ M p k := M_nonneg hp0 hp1 k
  have h_pair_bound : ‖((p * (1 - p) ^ 0 : ℝ) : ℂ) * e (((inv2Mod (k + 2) 1 * η : ℤ) : ℝ) / (3 ^ (k + 2) : ℝ)) *
        phi p (k + 1) (inv2Mod (k + 2) 1 * η) +
      ((p * (1 - p) ^ 1 : ℝ) : ℂ) * e (((inv2Mod (k + 2) 2 * η : ℤ) : ℝ) / (3 ^ (k + 2) : ℝ)) *
        phi p (k + 1) (inv2Mod (k + 2) 2 * η)‖ ≤
      (1 - (1 - p) ^ 2 - 2 * p ^ 2 * (1 - p) * (1 - Real.cos (Real.pi * ε / 2))) * M p k := by
    set η₀ := inv2Mod (k + 2) 1 * η
    set η₁ := inv2Mod (k + 2) 2 * η
    have h_sum_η₀ : Summable (fun b : ℕ =>
        ((p * (1 - p) ^ b : ℝ) : ℂ) *
        e (((inv2Mod (k + 1) (b + 1) * η₀ : ℤ) : ℝ) / (3 ^ (k + 1) : ℝ)) *
        phi p k (inv2Mod (k + 1) (b + 1) * η₀)) := by
      apply Summable.of_norm_bounded (g := fun b : ℕ => p * (1 - p) ^ b)
      · exact (summable_geometric_of_lt_one (by linarith) (by linarith)).mul_left p
      · intro b
        rw [norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg (le_of_lt hp0) (pow_nonneg (by linarith) _)),
          norm_e, mul_one]
        exact mul_le_of_le_one_right (mul_nonneg (le_of_lt hp0) (pow_nonneg (by linarith) _))
          (norm_phi_le_one hp0 hp1 k _)
    have h_sum_η₁ : Summable (fun b : ℕ =>
        ((p * (1 - p) ^ b : ℝ) : ℂ) *
        e (((inv2Mod (k + 1) (b + 1) * η₁ : ℤ) : ℝ) / (3 ^ (k + 1) : ℝ)) *
        phi p k (inv2Mod (k + 1) (b + 1) * η₁)) := by
      apply Summable.of_norm_bounded (g := fun b : ℕ => p * (1 - p) ^ b)
      · exact (summable_geometric_of_lt_one (by linarith) (by linarith)).mul_left p
      · intro b
        rw [norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg (le_of_lt hp0) (pow_nonneg (by linarith) _)),
          norm_e, mul_one]
        exact mul_le_of_le_one_right (mul_nonneg (le_of_lt hp0) (pow_nonneg (by linarith) _))
          (norm_phi_le_one hp0 hp1 k _)
    have h_split_η₀ : phi p (k + 1) η₀ =
        ((p * (1 - p) ^ 0 : ℝ) : ℂ) * e (((inv2Mod (k + 1) 1 * η₀ : ℤ) : ℝ) / (3 ^ (k + 1) : ℝ)) *
          phi p k (inv2Mod (k + 1) 1 * η₀) +
        ((p * (1 - p) ^ 1 : ℝ) : ℂ) * e (((inv2Mod (k + 1) 2 * η₀ : ℤ) : ℝ) / (3 ^ (k + 1) : ℝ)) *
          phi p k (inv2Mod (k + 1) 2 * η₀) +
        ∑' b : ℕ, ((p * (1 - p) ^ (b + 2) : ℝ) : ℂ) *
          e (((inv2Mod (k + 1) (b + 3) * η₀ : ℤ) : ℝ) / (3 ^ (k + 1) : ℝ)) *
          phi p k (inv2Mod (k + 1) (b + 3) * η₀) := by
      nth_rw 1 [phi]
      rw [h_sum_η₀.tsum_eq_zero_add]
      have h_sum_η₀' := (summable_nat_add_iff 1).mpr h_sum_η₀
      rw [h_sum_η₀'.tsum_eq_zero_add]
      simp only [Nat.zero_add, add_assoc, Nat.reduceAdd]
    have h_split_η₁ : phi p (k + 1) η₁ =
        ((p * (1 - p) ^ 0 : ℝ) : ℂ) * e (((inv2Mod (k + 1) 1 * η₁ : ℤ) : ℝ) / (3 ^ (k + 1) : ℝ)) *
          phi p k (inv2Mod (k + 1) 1 * η₁) +
        ∑' b : ℕ, ((p * (1 - p) ^ (b + 1) : ℝ) : ℂ) *
          e (((inv2Mod (k + 1) (b + 2) * η₁ : ℤ) : ℝ) / (3 ^ (k + 1) : ℝ)) *
          phi p k (inv2Mod (k + 1) (b + 2) * η₁) := by
      nth_rw 1 [phi]
      rw [h_sum_η₁.tsum_eq_zero_add]
    -- Bound the `(0, 0)` term, `(0, ≥2)` tail, and `(1, ≥1)` tail
    have h_00 : ‖((p * (1 - p) ^ 0 : ℝ) : ℂ) * e (((inv2Mod (k + 2) 1 * η : ℤ) : ℝ) / (3 ^ (k + 2) : ℝ)) *
        (((p * (1 - p) ^ 0 : ℝ) : ℂ) * e (((inv2Mod (k + 1) 1 * η₀ : ℤ) : ℝ) / (3 ^ (k + 1) : ℝ)) *
          phi p k (inv2Mod (k + 1) 1 * η₀))‖ ≤ p ^ 2 * M p k := by
      simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ p * (1 - p) ^ 0),
        norm_e, mul_one, one_mul]
      have h_le : ‖phi p k (inv2Mod (k + 1) 1 * η₀)‖ ≤ M p k :=
        norm_phi_le_M hp0 hp1 k (not_three_dvd_mul_inv2Mod (by omega) (not_three_dvd_mul_inv2Mod (by omega) hG.1))
      calc p * (1 - p) ^ 0 * (p * (1 - p) ^ 0 * ‖phi p k (inv2Mod (k + 1) 1 * η₀)‖)
          = p ^ 2 * ‖phi p k (inv2Mod (k + 1) 1 * η₀)‖ := by ring
        _ ≤ p ^ 2 * M p k := mul_le_mul_of_nonneg_left h_le (by positivity)
    have h_0_tail : ‖((p * (1 - p) ^ 0 : ℝ) : ℂ) * e (((inv2Mod (k + 2) 1 * η : ℤ) : ℝ) / (3 ^ (k + 2) : ℝ)) *
        ∑' b : ℕ, ((p * (1 - p) ^ (b + 2) : ℝ) : ℂ) *
          e (((inv2Mod (k + 1) (b + 3) * η₀ : ℤ) : ℝ) / (3 ^ (k + 1) : ℝ)) *
          phi p k (inv2Mod (k + 1) (b + 3) * η₀)‖ ≤ p * (1 - p) ^ 2 * M p k := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_e, mul_one]
      have h_s : Summable (fun b : ℕ => ((p * (1 - p) ^ (b + 2) : ℝ) : ℂ) *
          e (((inv2Mod (k + 1) (b + 3) * η₀ : ℤ) : ℝ) / (3 ^ (k + 1) : ℝ)) *
          phi p k (inv2Mod (k + 1) (b + 3) * η₀)) := by
        simpa [Nat.add_assoc] using (summable_nat_add_iff 2).mpr h_sum_η₀
      have h_tsum : ‖∑' b : ℕ, ((p * (1 - p) ^ (b + 2) : ℝ) : ℂ) *
          e (((inv2Mod (k + 1) (b + 3) * η₀ : ℤ) : ℝ) / (3 ^ (k + 1) : ℝ)) *
          phi p k (inv2Mod (k + 1) (b + 3) * η₀)‖ ≤ (1 - p) ^ 2 * M p k := by
        calc ‖∑' b : ℕ, _‖ ≤ ∑' b : ℕ, ‖((p * (1 - p) ^ (b + 2) : ℝ) : ℂ) *
            e (((inv2Mod (k + 1) (b + 3) * η₀ : ℤ) : ℝ) / (3 ^ (k + 1) : ℝ)) *
            phi p k (inv2Mod (k + 1) (b + 3) * η₀)‖ := norm_tsum_le_tsum_norm h_s.norm
          _ ≤ ∑' b : ℕ, (p * (1 - p) ^ b) * ((1 - p) ^ 2 * M p k) := by
              apply Summable.tsum_le_tsum _ h_s.norm
                (((summable_geometric_of_lt_one (by linarith) (by linarith)).mul_left p).mul_right _)
              intro b
              rw [norm_mul, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (mul_nonneg (le_of_lt hp0) (pow_nonneg (by linarith) _)),
                norm_e, mul_one]
              have h_le : ‖phi p k (inv2Mod (k + 1) (b + 3) * η₀)‖ ≤ M p k :=
                norm_phi_le_M hp0 hp1 k (not_three_dvd_mul_inv2Mod (by omega) (not_three_dvd_mul_inv2Mod (by omega) hG.1))
              calc p * (1 - p) ^ (b + 2) * ‖phi p k (inv2Mod (k + 1) (b + 3) * η₀)‖
                  ≤ p * (1 - p) ^ (b + 2) * M p k :=
                    mul_le_mul_of_nonneg_left h_le (mul_nonneg (le_of_lt hp0) (pow_nonneg (by linarith) _))
                _ = (p * (1 - p) ^ b) * ((1 - p) ^ 2 * M p k) := by ring
          _ = (1 - p) ^ 2 * M p k := by rw [tsum_mul_right, geom_tsum_eq_one hp0 hp1, one_mul]
      calc p * (1 - p) ^ 0 * ‖∑' b : ℕ, _‖
          ≤ p * (1 - p) ^ 0 * ((1 - p) ^ 2 * M p k) := mul_le_mul_of_nonneg_left h_tsum (by positivity)
        _ = p * (1 - p) ^ 2 * M p k := by ring
    have h_1_tail : ‖((p * (1 - p) ^ 1 : ℝ) : ℂ) * e (((inv2Mod (k + 2) 2 * η : ℤ) : ℝ) / (3 ^ (k + 2) : ℝ)) *
        ∑' b : ℕ, ((p * (1 - p) ^ (b + 1) : ℝ) : ℂ) *
          e (((inv2Mod (k + 1) (b + 2) * η₁ : ℤ) : ℝ) / (3 ^ (k + 1) : ℝ)) *
          phi p k (inv2Mod (k + 1) (b + 2) * η₁)‖ ≤ p * (1 - p) ^ 2 * M p k := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_e, mul_one]
      have h_s : Summable (fun b : ℕ => ((p * (1 - p) ^ (b + 1) : ℝ) : ℂ) *
          e (((inv2Mod (k + 1) (b + 2) * η₁ : ℤ) : ℝ) / (3 ^ (k + 1) : ℝ)) *
          phi p k (inv2Mod (k + 1) (b + 2) * η₁)) := by
        simpa [Nat.add_assoc] using (summable_nat_add_iff 1).mpr h_sum_η₁
      have h_tsum : ‖∑' b : ℕ, ((p * (1 - p) ^ (b + 1) : ℝ) : ℂ) *
          e (((inv2Mod (k + 1) (b + 2) * η₁ : ℤ) : ℝ) / (3 ^ (k + 1) : ℝ)) *
          phi p k (inv2Mod (k + 1) (b + 2) * η₁)‖ ≤ (1 - p) * M p k := by
        calc ‖∑' b : ℕ, _‖ ≤ ∑' b : ℕ, ‖((p * (1 - p) ^ (b + 1) : ℝ) : ℂ) *
            e (((inv2Mod (k + 1) (b + 2) * η₁ : ℤ) : ℝ) / (3 ^ (k + 1) : ℝ)) *
            phi p k (inv2Mod (k + 1) (b + 2) * η₁)‖ := norm_tsum_le_tsum_norm h_s.norm
          _ ≤ ∑' b : ℕ, (p * (1 - p) ^ b) * ((1 - p) * M p k) := by
              apply Summable.tsum_le_tsum _ h_s.norm
                (((summable_geometric_of_lt_one (by linarith) (by linarith)).mul_left p).mul_right _)
              intro b
              rw [norm_mul, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (mul_nonneg (le_of_lt hp0) (pow_nonneg (by linarith) _)),
                norm_e, mul_one]
              have h_le : ‖phi p k (inv2Mod (k + 1) (b + 2) * η₁)‖ ≤ M p k :=
                norm_phi_le_M hp0 hp1 k (not_three_dvd_mul_inv2Mod (by omega) (not_three_dvd_mul_inv2Mod (by omega) hG.1))
              calc p * (1 - p) ^ (b + 1) * ‖phi p k (inv2Mod (k + 1) (b + 2) * η₁)‖
                  ≤ p * (1 - p) ^ (b + 1) * M p k :=
                    mul_le_mul_of_nonneg_left h_le (mul_nonneg (le_of_lt hp0) (pow_nonneg (by linarith) _))
                _ = (p * (1 - p) ^ b) * ((1 - p) * M p k) := by ring
          _ = (1 - p) * M p k := by rw [tsum_mul_right, geom_tsum_eq_one hp0 hp1, one_mul]
      calc p * (1 - p) ^ 1 * ‖∑' b : ℕ, _‖
          ≤ p * (1 - p) ^ 1 * ((1 - p) * M p k) := mul_le_mul_of_nonneg_left h_tsum (by positivity)
        _ = p * (1 - p) ^ 2 * M p k := by ring
    -- Now pair `(0, 1)` and `(1, 0)`
    have h_freq_eq : phi p k (inv2Mod (k + 1) 2 * η₀) = phi p k (inv2Mod (k + 1) 1 * η₁) := by
      apply phi_eq_of_modEq k
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      have hcop : Nat.Coprime 2 (3 ^ k) := Nat.Coprime.pow_right k (by norm_num)
      have h_inv : ∀ m a : ℕ, k ≤ m → ((inv2Mod m a : ℤ) : ZMod (3 ^ k)) = ((2 ^ a : ZMod (3 ^ k))⁻¹) := by
        intro m a hm
        have h_dvd_m : (3 ^ k : ℤ) ∣ (3 ^ m : ℕ) := by
          push_cast
          exact pow_dvd_pow 3 hm
        have h_mul_m : ((2 ^ a : ℤ) : ZMod (3 ^ m)) * ((inv2Mod m a : ℤ) : ZMod (3 ^ m)) = 1 := by
          unfold inv2Mod
          push_cast
          rw [ZMod.natCast_zmod_val]
          exact ZMod.mul_inv_of_unit _ ((ZMod.unitOfCoprime 2 (Nat.Coprime.pow_right m (by norm_num))).isUnit.pow a)
        have h_dvd_1 : ((3 ^ m : ℕ) : ℤ) ∣ (2 ^ a : ℤ) * inv2Mod m a - 1 := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          simpa using sub_eq_zero.mpr h_mul_m
        have h_dvd_k : (3 ^ k : ℤ) ∣ (2 ^ a : ℤ) * inv2Mod m a - 1 := dvd_trans h_dvd_m h_dvd_1
        have h_mul_k : (2 ^ a : ZMod (3 ^ k)) * ((inv2Mod m a : ℤ) : ZMod (3 ^ k)) = 1 := by
          have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (3 ^ k)).mpr h_dvd_k
          push_cast at this
          exact sub_eq_zero.mp this
        have hu : IsUnit (2 ^ a : ZMod (3 ^ k)) := (ZMod.unitOfCoprime 2 hcop).isUnit.pow a
        calc ((inv2Mod m a : ℤ) : ZMod (3 ^ k))
            = (2 ^ a : ZMod (3 ^ k))⁻¹ * ((2 ^ a : ZMod (3 ^ k)) * ((inv2Mod m a : ℤ) : ZMod (3 ^ k))) := by
              rw [← mul_assoc, ZMod.inv_mul_of_unit _ hu, one_mul]
          _ = (2 ^ a : ZMod (3 ^ k))⁻¹ := by rw [h_mul_k, mul_one]
      simp only [η₀, η₁]
      push_cast
      rw [h_inv (k + 1) 2 (by omega), h_inv (k + 2) 1 (by omega),
        h_inv (k + 1) 1 (by omega), h_inv (k + 2) 2 (by omega)]
      ring
    -- Pair `(0, 1)` and `(1, 0)`:
    set t₁ : ℝ := ((inv2Mod (k + 2) 1 * η : ℤ) : ℝ) / (3 ^ (k + 2) : ℝ) +
        ((inv2Mod (k + 1) 2 * η₀ : ℤ) : ℝ) / (3 ^ (k + 1) : ℝ)
    set t₂ : ℝ := ((inv2Mod (k + 2) 2 * η : ℤ) : ℝ) / (3 ^ (k + 2) : ℝ) +
        ((inv2Mod (k + 1) 1 * η₁ : ℤ) : ℝ) / (3 ^ (k + 1) : ℝ)
    have h_phase_diff : ∃ m : ℤ, t₁ - t₂ - (((inv2Mod (k + 2) 2 * η : ℤ) : ℝ) / (3 ^ (k + 2) : ℝ)) = m := by
      have h_zmod : ((inv2Mod (k + 2) 1 * η + 3 * (inv2Mod (k + 1) 2 * η₀) -
          (inv2Mod (k + 2) 2 * η + 3 * (inv2Mod (k + 1) 1 * η₁)) -
          inv2Mod (k + 2) 2 * η : ℤ) : ZMod (3 ^ (k + 2))) = 0 := by
        have hcop : Nat.Coprime 2 (3 ^ (k + 2)) := Nat.Coprime.pow_right (k + 2) (by norm_num)
        have h2 : (2 : ZMod (3 ^ (k + 2))) * (2 : ZMod (3 ^ (k + 2)))⁻¹ = 1 :=
          ZMod.mul_inv_of_unit 2 (ZMod.unitOfCoprime 2 hcop).isUnit
        have h_inv_k2 : ∀ a : ℕ, ((inv2Mod (k + 2) a : ℤ) : ZMod (3 ^ (k + 2))) =
            ((2 ^ a : ZMod (3 ^ (k + 2)))⁻¹) := by
          intro a
          unfold inv2Mod
          push_cast
          rw [ZMod.natCast_zmod_val]
        have h_3_inv_k1 : ∀ a : ℕ, ((3 * inv2Mod (k + 1) a : ℤ) : ZMod (3 ^ (k + 2))) =
            3 * ((2 ^ a : ZMod (3 ^ (k + 2)))⁻¹) := by
          intro a
          have h_mul1 : ((2 ^ a : ℤ) : ZMod (3 ^ (k + 1))) * ((inv2Mod (k + 1) a : ℤ) : ZMod (3 ^ (k + 1))) = 1 := by
            unfold inv2Mod
            push_cast
            rw [ZMod.natCast_zmod_val]
            exact ZMod.mul_inv_of_unit _ ((ZMod.unitOfCoprime 2 (Nat.Coprime.pow_right (k + 1) (by norm_num))).isUnit.pow a)
          have h_dvd1 : ((3 ^ (k + 1) : ℕ) : ℤ) ∣ (2 ^ a : ℤ) * inv2Mod (k + 1) a - 1 := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
            push_cast
            simpa using sub_eq_zero.mpr h_mul1
          have h_dvd2 : ((3 ^ (k + 2) : ℕ) : ℤ) ∣ 3 * ((2 ^ a : ℤ) * inv2Mod (k + 1) a - 1) := by
            rcases h_dvd1 with ⟨c, hc⟩
            refine ⟨c, ?_⟩
            rw [hc]
            push_cast
            ring
          have h_z2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (3 ^ (k + 2))).mpr h_dvd2
          push_cast at h_z2
          have hu : IsUnit (2 ^ a : ZMod (3 ^ (k + 2))) := (ZMod.unitOfCoprime 2 hcop).isUnit.pow a
          push_cast
          calc (3 : ZMod (3 ^ (k + 2))) * ((inv2Mod (k + 1) a : ℤ) : ZMod (3 ^ (k + 2)))
              = (2 ^ a : ZMod (3 ^ (k + 2)))⁻¹ * ((2 ^ a : ZMod (3 ^ (k + 2))) *
                  (3 * ((inv2Mod (k + 1) a : ℤ) : ZMod (3 ^ (k + 2))))) := by
                rw [← mul_assoc, ZMod.inv_mul_of_unit _ hu, one_mul]
            _ = (2 ^ a : ZMod (3 ^ (k + 2)))⁻¹ * 3 := by
                have h_eq : (2 ^ a : ZMod (3 ^ (k + 2))) * (3 * ((inv2Mod (k + 1) a : ℤ) : ZMod (3 ^ (k + 2)))) = 3 := by
                  linear_combination h_z2
                rw [h_eq]
            _ = 3 * (2 ^ a : ZMod (3 ^ (k + 2)))⁻¹ := by ring
        simp only [η₀, η₁]
        push_cast
        rw [h_inv_k2 1, h_inv_k2 2]
        have h3_1 : (3 : ZMod (3 ^ (k + 2))) * ((inv2Mod (k + 1) 1 : ℤ) : ZMod (3 ^ (k + 2))) =
            3 * ((2 ^ 1 : ZMod (3 ^ (k + 2)))⁻¹) := by
          simpa using h_3_inv_k1 1
        have h3_2 : (3 : ZMod (3 ^ (k + 2))) * ((inv2Mod (k + 1) 2 : ℤ) : ZMod (3 ^ (k + 2))) =
            3 * ((2 ^ 2 : ZMod (3 ^ (k + 2)))⁻¹) := by
          simpa using h_3_inv_k1 2
        calc (2 ^ 1 : ZMod (3 ^ (k + 2)))⁻¹ * ↑η +
              3 * (((inv2Mod (k + 1) 2 : ℤ) : ZMod (3 ^ (k + 2))) * ((2 ^ 1 : ZMod (3 ^ (k + 2)))⁻¹ * ↑η)) -
            ((2 ^ 2 : ZMod (3 ^ (k + 2)))⁻¹ * ↑η +
              3 * (((inv2Mod (k + 1) 1 : ℤ) : ZMod (3 ^ (k + 2))) * ((2 ^ 2 : ZMod (3 ^ (k + 2)))⁻¹ * ↑η))) -
            (2 ^ 2 : ZMod (3 ^ (k + 2)))⁻¹ * ↑η
            = (2 ^ 1 : ZMod (3 ^ (k + 2)))⁻¹ * ↑η +
              (3 * ((inv2Mod (k + 1) 2 : ℤ) : ZMod (3 ^ (k + 2)))) * ((2 ^ 1 : ZMod (3 ^ (k + 2)))⁻¹ * ↑η) -
              ((2 ^ 2 : ZMod (3 ^ (k + 2)))⁻¹ * ↑η +
              (3 * ((inv2Mod (k + 1) 1 : ℤ) : ZMod (3 ^ (k + 2)))) * ((2 ^ 2 : ZMod (3 ^ (k + 2)))⁻¹ * ↑η)) -
              (2 ^ 2 : ZMod (3 ^ (k + 2)))⁻¹ * ↑η := by ring
          _ = (2 ^ 1 : ZMod (3 ^ (k + 2)))⁻¹ * ↑η +
              (3 * (2 ^ 2 : ZMod (3 ^ (k + 2)))⁻¹) * ((2 ^ 1 : ZMod (3 ^ (k + 2)))⁻¹ * ↑η) -
              ((2 ^ 2 : ZMod (3 ^ (k + 2)))⁻¹ * ↑η +
              (3 * (2 ^ 1 : ZMod (3 ^ (k + 2)))⁻¹) * ((2 ^ 2 : ZMod (3 ^ (k + 2)))⁻¹ * ↑η)) -
              (2 ^ 2 : ZMod (3 ^ (k + 2)))⁻¹ * ↑η := by rw [h3_1, h3_2]
          _ = ((2 ^ 1 : ZMod (3 ^ (k + 2)))⁻¹ - 2 * (2 ^ 2 : ZMod (3 ^ (k + 2)))⁻¹) * ↑η := by ring
          _ = 0 := by
              have hu2 : IsUnit (2 : ZMod (3 ^ (k + 2))) := (ZMod.unitOfCoprime 2 hcop).isUnit
              have h_21 : (2 ^ 1 : ZMod (3 ^ (k + 2)))⁻¹ = 2 * (2 ^ 2 : ZMod (3 ^ (k + 2)))⁻¹ := by
                have h4 : (2 ^ 2 : ZMod (3 ^ (k + 2))) * (2 ^ 2 : ZMod (3 ^ (k + 2)))⁻¹ = 1 :=
                  ZMod.mul_inv_of_unit _ (hu2.pow 2)
                calc (2 ^ 1 : ZMod (3 ^ (k + 2)))⁻¹
                    = (2 : ZMod (3 ^ (k + 2)))⁻¹ * ((2 ^ 2 : ZMod (3 ^ (k + 2))) * (2 ^ 2 : ZMod (3 ^ (k + 2)))⁻¹) := by
                      rw [h4, mul_one, pow_one]
                  _ = (2 * (2 : ZMod (3 ^ (k + 2)))⁻¹) * (2 * (2 ^ 2 : ZMod (3 ^ (k + 2)))⁻¹) := by ring
                  _ = 2 * (2 ^ 2 : ZMod (3 ^ (k + 2)))⁻¹ := by rw [h2, one_mul]
              rw [h_21, sub_self, zero_mul]
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h_zmod
      rcases h_zmod with ⟨m, hm⟩
      refine ⟨m, ?_⟩
      have h3 : (3 ^ (k + 2) : ℝ) ≠ 0 := by positivity
      simp only [t₁, t₂]
      field_simp [h3]
      have hm' : ((inv2Mod (k + 2) 1 * η + 3 * (inv2Mod (k + 1) 2 * η₀) -
          (inv2Mod (k + 2) 2 * η + 3 * (inv2Mod (k + 1) 1 * η₁)) -
          inv2Mod (k + 2) 2 * η : ℤ) : ℝ) = ((3 ^ (k + 2) : ℕ) : ℝ) * (m : ℝ) := by
        exact_mod_cast hm
      push_cast at hm' ⊢
      linear_combination (3 : ℝ) ^ (k + 1) * hm'
    have h_cos_diff : |Real.cos (Real.pi * (t₁ - t₂))| ≤ Real.cos (Real.pi * ε / 2) := by
      rcases h_phase_diff with ⟨m, hm⟩
      have ht : Real.pi * (t₁ - t₂) = Real.pi * (((inv2Mod (k + 2) 2 * η : ℤ) : ℝ) / (3 ^ (k + 2) : ℝ)) + (m : ℤ) * Real.pi := by
        linear_combination Real.pi * hm
      rw [ht, Real.cos_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
      exact h_cos
    have h_01_10 : ‖((p * (1 - p) ^ 0 : ℝ) : ℂ) * e (((inv2Mod (k + 2) 1 * η : ℤ) : ℝ) / (3 ^ (k + 2) : ℝ)) *
          (((p * (1 - p) ^ 1 : ℝ) : ℂ) * e (((inv2Mod (k + 1) 2 * η₀ : ℤ) : ℝ) / (3 ^ (k + 1) : ℝ)) *
            phi p k (inv2Mod (k + 1) 2 * η₀)) +
        ((p * (1 - p) ^ 1 : ℝ) : ℂ) * e (((inv2Mod (k + 2) 2 * η : ℤ) : ℝ) / (3 ^ (k + 2) : ℝ)) *
          (((p * (1 - p) ^ 0 : ℝ) : ℂ) * e (((inv2Mod (k + 1) 1 * η₁ : ℤ) : ℝ) / (3 ^ (k + 1) : ℝ)) *
            phi p k (inv2Mod (k + 1) 1 * η₁))‖ ≤
        2 * p ^ 2 * (1 - p) * Real.cos (Real.pi * ε / 2) * M p k := by
      have h_fac : ((p * (1 - p) ^ 0 : ℝ) : ℂ) * e (((inv2Mod (k + 2) 1 * η : ℤ) : ℝ) / (3 ^ (k + 2) : ℝ)) *
            (((p * (1 - p) ^ 1 : ℝ) : ℂ) * e (((inv2Mod (k + 1) 2 * η₀ : ℤ) : ℝ) / (3 ^ (k + 1) : ℝ)) *
              phi p k (inv2Mod (k + 1) 2 * η₀)) +
          ((p * (1 - p) ^ 1 : ℝ) : ℂ) * e (((inv2Mod (k + 2) 2 * η : ℤ) : ℝ) / (3 ^ (k + 2) : ℝ)) *
            (((p * (1 - p) ^ 0 : ℝ) : ℂ) * e (((inv2Mod (k + 1) 1 * η₁ : ℤ) : ℝ) / (3 ^ (k + 1) : ℝ)) *
              phi p k (inv2Mod (k + 1) 1 * η₁)) =
          ((p ^ 2 * (1 - p) : ℝ) : ℂ) * (e t₁ + e t₂) * phi p k (inv2Mod (k + 1) 1 * η₁) := by
        rw [← h_freq_eq, e_add, e_add]
        push_cast
        ring
      rw [h_fac, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_e_add_e]
      have h_le_Mk : ‖phi p k (inv2Mod (k + 1) 1 * η₁)‖ ≤ M p k :=
        norm_phi_le_M hp0 hp1 k (not_three_dvd_mul_inv2Mod (by omega) (not_three_dvd_mul_inv2Mod (by omega) hG.1))
      calc p ^ 2 * (1 - p) * (2 * |Real.cos (Real.pi * (t₁ - t₂))|) * ‖phi p k (inv2Mod (k + 1) 1 * η₁)‖
          ≤ p ^ 2 * (1 - p) * (2 * Real.cos (Real.pi * ε / 2)) * M p k := by
            apply mul_le_mul
            · apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_cos_diff (by norm_num)) (by positivity)
            · exact h_le_Mk
            · exact norm_nonneg _
            · apply mul_nonneg (by positivity)
              apply mul_nonneg (by norm_num)
              linarith [abs_nonneg (Real.cos (Real.pi * (t₁ - t₂)))]
        _ = 2 * p ^ 2 * (1 - p) * Real.cos (Real.pi * ε / 2) * M p k := by ring
    -- Combine all four pieces
    have h_eq_sum : ((p * (1 - p) ^ 0 : ℝ) : ℂ) * e (((inv2Mod (k + 2) 1 * η : ℤ) : ℝ) / (3 ^ (k + 2) : ℝ)) *
          phi p (k + 1) (inv2Mod (k + 2) 1 * η) +
        ((p * (1 - p) ^ 1 : ℝ) : ℂ) * e (((inv2Mod (k + 2) 2 * η : ℤ) : ℝ) / (3 ^ (k + 2) : ℝ)) *
          phi p (k + 1) (inv2Mod (k + 2) 2 * η) =
        (((p * (1 - p) ^ 0 : ℝ) : ℂ) * e (((inv2Mod (k + 2) 1 * η : ℤ) : ℝ) / (3 ^ (k + 2) : ℝ)) *
          (((p * (1 - p) ^ 0 : ℝ) : ℂ) * e (((inv2Mod (k + 1) 1 * η₀ : ℤ) : ℝ) / (3 ^ (k + 1) : ℝ)) *
            phi p k (inv2Mod (k + 1) 1 * η₀))) +
        (((p * (1 - p) ^ 0 : ℝ) : ℂ) * e (((inv2Mod (k + 2) 1 * η : ℤ) : ℝ) / (3 ^ (k + 2) : ℝ)) *
          (((p * (1 - p) ^ 1 : ℝ) : ℂ) * e (((inv2Mod (k + 1) 2 * η₀ : ℤ) : ℝ) / (3 ^ (k + 1) : ℝ)) *
            phi p k (inv2Mod (k + 1) 2 * η₀)) +
        ((p * (1 - p) ^ 1 : ℝ) : ℂ) * e (((inv2Mod (k + 2) 2 * η : ℤ) : ℝ) / (3 ^ (k + 2) : ℝ)) *
          (((p * (1 - p) ^ 0 : ℝ) : ℂ) * e (((inv2Mod (k + 1) 1 * η₁ : ℤ) : ℝ) / (3 ^ (k + 1) : ℝ)) *
            phi p k (inv2Mod (k + 1) 1 * η₁))) +
        (((p * (1 - p) ^ 0 : ℝ) : ℂ) * e (((inv2Mod (k + 2) 1 * η : ℤ) : ℝ) / (3 ^ (k + 2) : ℝ)) *
          ∑' b : ℕ, ((p * (1 - p) ^ (b + 2) : ℝ) : ℂ) *
            e (((inv2Mod (k + 1) (b + 3) * η₀ : ℤ) : ℝ) / (3 ^ (k + 1) : ℝ)) *
            phi p k (inv2Mod (k + 1) (b + 3) * η₀)) +
        (((p * (1 - p) ^ 1 : ℝ) : ℂ) * e (((inv2Mod (k + 2) 2 * η : ℤ) : ℝ) / (3 ^ (k + 2) : ℝ)) *
          ∑' b : ℕ, ((p * (1 - p) ^ (b + 1) : ℝ) : ℂ) *
            e (((inv2Mod (k + 1) (b + 2) * η₁ : ℤ) : ℝ) / (3 ^ (k + 1) : ℝ)) *
            phi p k (inv2Mod (k + 1) (b + 2) * η₁)) := by
      nth_rw 1 [h_split_η₀]
      nth_rw 1 [h_split_η₁]
      ring
    rw [h_eq_sum]
    refine le_trans (norm_add_le _ _) ?_
    refine le_trans (add_le_add (norm_add_le _ _) le_rfl) ?_
    refine le_trans (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl) ?_
    refine le_trans (add_le_add (add_le_add (add_le_add h_00 h_01_10) h_0_tail) h_1_tail) ?_
    apply le_of_eq
    ring
  calc
    ‖phi p (k + 2) η‖
      ≤ ‖((p * (1 - p) ^ 0 : ℝ) : ℂ) * e (((inv2Mod (k + 2) 1 * η : ℤ) : ℝ) / (3 ^ (k + 2) : ℝ)) *
            phi p (k + 1) (inv2Mod (k + 2) 1 * η) +
          ((p * (1 - p) ^ 1 : ℝ) : ℂ) * e (((inv2Mod (k + 2) 2 * η : ℤ) : ℝ) / (3 ^ (k + 2) : ℝ)) *
            phi p (k + 1) (inv2Mod (k + 2) 2 * η)‖ +
        ‖∑' a : ℕ, ((p * (1 - p) ^ (a + 2) : ℝ) : ℂ) *
            e (((inv2Mod (k + 2) (a + 3) * η : ℤ) : ℝ) / (3 ^ (k + 2) : ℝ)) *
            phi p (k + 1) (inv2Mod (k + 2) (a + 3) * η)‖ := by
        rw [h_split_outer]
        exact norm_add_le _ _
    _ ≤ (1 - (1 - p) ^ 2 - 2 * p ^ 2 * (1 - p) * (1 - Real.cos (Real.pi * ε / 2))) * M p k +
        (1 - p) ^ 2 * M p k := add_le_add h_pair_bound h_tail_a
    _ = (1 - 2 * p ^ 2 * (1 - p) * (1 - Real.cos (Real.pi * ε / 2))) * M p k := by ring

end SyracuseFourier
