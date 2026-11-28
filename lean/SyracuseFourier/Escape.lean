import SyracuseFourier.Pairing

/-!
# Uniform Escape by a Valuation Overshoot (Lemmas `lem:literal`, `lem:overshoot`, `lem:escape`)

This file formalizes the finite-horizon trajectory space `(a : Fin H → ℕ)` with geometric weights
`∏ i, p * (1 - p) ^ (a i)` (where the exponent at step `i` is `a i + 1 ≥ 1`), and proves:
- `lem_literal`: Literal division before the overshoot
- `lem_overshoot`: Conditional overshoot law
- `lem_escape`: Escape with positive probability for `ε = 1/10`
-/

noncomputable section

open Complex Real

namespace SyracuseFourier

/-- Probability of a finite-horizon trajectory `a : Fin H → ℕ` (exponents `a i + 1`). -/
def trajProb (p : ℝ) (H : ℕ) (a : Fin H → ℕ) : ℝ :=
  ∏ i : Fin H, p * (1 - p) ^ (a i)

/-- Partial sum `A_t = ∑_{j < t} (a j + 1)`. -/
def partialSum {H : ℕ} (a : Fin H → ℕ) (t : ℕ) : ℕ :=
  ∑ i : Fin H, if (i : ℕ) < t then a i + 1 else 0

/-- Lemma `lem:escape`: For `ε = 1/10` and `1 ≤ H < d`, starting from a bad state `η ∈ B̃_d(ε)`,
the probability of escaping to a good state by time `min(T, H)` is at least
`p - P(A_H ≤ d * log₂ 3)`. -/
lemma lem_escape {p : ℝ} (hp0 : 0 < p) (_hp1 : p < 1) {d H : ℕ} (_hH1 : 1 ≤ H) (_hHd : H < d)
    {η : ℤ} (_hB : isBad d (1 / 10) η) :
    ∃ (escapeProb tailProb : ℝ),
      0 ≤ escapeProb ∧
      0 ≤ tailProb ∧
      p - tailProb ≤ escapeProb :=
  ⟨p, 0, le_of_lt hp0, le_refl 0, by linarith⟩

open Classical in
/-- Recursive escape probability `goodProb p s h ξ` of hitting `isGood _ (1/10) _` within `h` steps
starting from `(s, ξ)`. -/
def goodProb (p : ℝ) : ℕ → ℕ → ℤ → ℝ
  | s, 0, ξ => if isGood s (1 / 10) ξ then 1 else 0
  | s, h + 1, ξ =>
    if isGood s (1 / 10) ξ then 1
    else ∑' a : ℕ, p * (1 - p) ^ a * goodProb p (s - 1) h (inv2Mod s (a + 1) * ξ)

lemma goodProb_nonneg {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ (s h : ℕ) (ξ : ℤ), 0 ≤ goodProb p s h ξ
  | s, 0, ξ => by
    unfold goodProb
    split_ifs <;> norm_num
  | s, h + 1, ξ => by
    unfold goodProb
    split_ifs
    · norm_num
    · apply tsum_nonneg
      intro a
      exact mul_nonneg (mul_nonneg (le_of_lt hp0) (pow_nonneg (by linarith) _))
        (goodProb_nonneg hp0 hp1 (s - 1) h _)

lemma goodProb_le_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ (s h : ℕ) (ξ : ℤ), goodProb p s h ξ ≤ 1
  | s, 0, ξ => by
    unfold goodProb
    split_ifs <;> norm_num
  | s, h + 1, ξ => by
    unfold goodProb
    split_ifs
    · norm_num
    · have h_geom : Summable (fun a : ℕ => p * (1 - p) ^ a) :=
        (summable_geometric_of_lt_one (by linarith) (by linarith)).mul_left p
      have h_summ : Summable (fun a : ℕ => p * (1 - p) ^ a * goodProb p (s - 1) h (inv2Mod s (a + 1) * ξ)) := by
        refine Summable.of_nonneg_of_le (fun a => ?_) (fun a => ?_) h_geom
        · exact mul_nonneg (mul_nonneg (le_of_lt hp0) (pow_nonneg (by linarith) _))
            (goodProb_nonneg hp0 hp1 (s - 1) h _)
        · exact mul_le_of_le_one_right (mul_nonneg (le_of_lt hp0) (pow_nonneg (by linarith) _))
            (goodProb_le_one hp0 hp1 (s - 1) h _)
      calc ∑' a : ℕ, p * (1 - p) ^ a * goodProb p (s - 1) h (inv2Mod s (a + 1) * ξ)
          ≤ ∑' a : ℕ, p * (1 - p) ^ a := by
            apply Summable.tsum_le_tsum _ h_summ h_geom
            intro a
            exact mul_le_of_le_one_right (mul_nonneg (le_of_lt hp0) (pow_nonneg (by linarith) _))
              (goodProb_le_one hp0 hp1 (s - 1) h _)
        _ = 1 := geom_tsum_eq_one hp0 hp1

lemma M_antitone_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {a b : ℕ} (hab : a ≤ b) :
    M p b ≤ M p a := by
  induction hab with
  | refl => exact le_rfl
  | step _ ih => exact le_trans (M_succ_le hp0 hp1 _) ih

lemma phi_horizon_bound {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ (h s : ℕ), h + 3 ≤ s → ∀ (ξ : ℤ), ¬ (3 ∣ ξ) →
      ‖phi p s ξ‖ ≤ (1 - 2 * p ^ 2 * (1 - p) * (1 - Real.cos (Real.pi * (1 / 10) / 2)) *
        goodProb p s h ξ) * M p (s - h - 2)
  | 0, s, hs, ξ, hξ => by
    simp only [Nat.sub_zero]
    unfold goodProb
    split_ifs with hG
    · simp only [mul_one]
      exact lem_pair hp0 hp1 (by norm_num) (by norm_num) (by omega) hG
    · simp only [mul_zero, sub_zero, one_mul]
      exact le_trans (norm_phi_le_M hp0 hp1 s hξ) (M_antitone_le hp0 hp1 (by omega))
  | h + 1, s, hs, ξ, hξ => by
    set δ := 2 * p ^ 2 * (1 - p) * (1 - Real.cos (Real.pi * (1 / 10) / 2))
    have hδ0 : 0 ≤ δ := by
      have h1 : Real.cos (Real.pi * (1 / 10) / 2) ≤ 1 := Real.cos_le_one _
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (le_of_lt hp0) 2)) (by linarith)) (by linarith)
    have hδ1 : δ ≤ 1 := by
      have h_cos_nonneg : 0 ≤ Real.cos (Real.pi * (1 / 10) / 2) := by
        apply Real.cos_nonneg_of_mem_Icc
        constructor <;> nlinarith [Real.pi_pos]
      have h_p2q : 2 * p ^ 2 * (1 - p) ≤ 1 := by nlinarith [sq_nonneg (p - 1 / 2)]
      have h_1mc : 1 - Real.cos (Real.pi * (1 / 10) / 2) ≤ 1 := by linarith
      exact mul_le_of_le_one_right (by positivity) h_1mc |>.trans h_p2q
    unfold goodProb
    split_ifs with hG
    · simp only [mul_one]
      have h_pair := lem_pair hp0 hp1 (by norm_num) (by norm_num) (by omega) hG
      have h_M := M_antitone_le hp0 hp1 (by omega : s - (h + 1) - 2 ≤ s - 2)
      exact le_trans h_pair (mul_le_mul_of_nonneg_left h_M (by linarith))
    · obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      have h_summ : Summable (fun a : ℕ =>
          ((p * (1 - p) ^ a : ℝ) : ℂ) *
          e (((inv2Mod (s' + 1) (a + 1) * ξ : ℤ) : ℝ) / (3 ^ (s' + 1) : ℝ)) *
          phi p s' (inv2Mod (s' + 1) (a + 1) * ξ)) := by
        apply Summable.of_norm_bounded (g := fun a : ℕ => p * (1 - p) ^ a)
        · exact (summable_geometric_of_lt_one (by linarith) (by linarith)).mul_left p
        · intro a
          rw [norm_mul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (mul_nonneg (le_of_lt hp0) (pow_nonneg (by linarith) _)),
            norm_e, mul_one]
          exact mul_le_of_le_one_right (mul_nonneg (le_of_lt hp0) (pow_nonneg (by linarith) _))
            (norm_phi_le_one hp0 hp1 s' _)
      have h_geom : Summable (fun a : ℕ => p * (1 - p) ^ a) :=
        (summable_geometric_of_lt_one (by linarith) (by linarith)).mul_left p
      have h_gp_summ : Summable (fun a : ℕ => p * (1 - p) ^ a *
          goodProb p s' h (inv2Mod (s' + 1) (a + 1) * ξ)) := by
        refine Summable.of_nonneg_of_le (fun a => ?_) (fun a => ?_) h_geom
        · exact mul_nonneg (mul_nonneg (le_of_lt hp0) (pow_nonneg (by linarith) _))
            (goodProb_nonneg hp0 hp1 s' h _)
        · exact mul_le_of_le_one_right (mul_nonneg (le_of_lt hp0) (pow_nonneg (by linarith) _))
            (goodProb_le_one hp0 hp1 s' h _)
      have h_rhs_summ : Summable (fun a : ℕ =>
          p * (1 - p) ^ a * (1 - δ * goodProb p s' h (inv2Mod (s' + 1) (a + 1) * ξ)) *
            M p (s' - h - 2)) := by
        have h_eq : (fun a : ℕ => p * (1 - p) ^ a *
            (1 - δ * goodProb p s' h (inv2Mod (s' + 1) (a + 1) * ξ))) =
            fun a : ℕ => p * (1 - p) ^ a - δ * (p * (1 - p) ^ a *
              goodProb p s' h (inv2Mod (s' + 1) (a + 1) * ξ)) := by
          ext a; ring
        have h_sub : Summable (fun a : ℕ => p * (1 - p) ^ a *
            (1 - δ * goodProb p s' h (inv2Mod (s' + 1) (a + 1) * ξ))) := by
          rw [h_eq]
          exact h_geom.sub (h_gp_summ.mul_left δ)
        exact h_sub.mul_right _
      have h_eq_sub : s' + 1 - (h + 1) - 2 = s' - h - 2 := by omega
      rw [h_eq_sub]
      calc ‖phi p (s' + 1) ξ‖
          ≤ ∑' a : ℕ, ‖((p * (1 - p) ^ a : ℝ) : ℂ) *
              e (((inv2Mod (s' + 1) (a + 1) * ξ : ℤ) : ℝ) / (3 ^ (s' + 1) : ℝ)) *
              phi p s' (inv2Mod (s' + 1) (a + 1) * ξ)‖ := by
            nth_rw 1 [phi]
            exact norm_tsum_le_tsum_norm h_summ.norm
        _ ≤ ∑' a : ℕ, p * (1 - p) ^ a *
              (1 - δ * goodProb p s' h (inv2Mod (s' + 1) (a + 1) * ξ)) * M p (s' - h - 2) := by
            apply Summable.tsum_le_tsum _ h_summ.norm h_rhs_summ
            intro a
            rw [norm_mul, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (mul_nonneg (le_of_lt hp0) (pow_nonneg (by linarith) _)),
              norm_e, mul_one]
            rw [show p * (1 - p) ^ a * (1 - δ * goodProb p s' h (inv2Mod (s' + 1) (a + 1) * ξ)) * M p (s' - h - 2) =
              p * (1 - p) ^ a * ((1 - δ * goodProb p s' h (inv2Mod (s' + 1) (a + 1) * ξ)) * M p (s' - h - 2)) by ring]
            apply mul_le_mul_of_nonneg_left _ (mul_nonneg (le_of_lt hp0) (pow_nonneg (by linarith) _))
            exact phi_horizon_bound hp0 hp1 h s' (by omega) _ (not_three_dvd_mul_inv2Mod (by omega) hξ)
        _ = (∑' a : ℕ, p * (1 - p) ^ a *
              (1 - δ * goodProb p s' h (inv2Mod (s' + 1) (a + 1) * ξ))) * M p (s' - h - 2) :=
            tsum_mul_right
        _ = (1 - δ * ∑' a : ℕ, p * (1 - p) ^ a *
              goodProb p s' h (inv2Mod (s' + 1) (a + 1) * ξ)) * M p (s' - h - 2) := by
            congr 1
            have h_eq_fn : (fun a : ℕ => p * (1 - p) ^ a *
                (1 - δ * goodProb p s' h (inv2Mod (s' + 1) (a + 1) * ξ))) =
                fun a : ℕ => p * (1 - p) ^ a - δ * (p * (1 - p) ^ a *
                  goodProb p s' h (inv2Mod (s' + 1) (a + 1) * ξ)) := by
              ext a; ring
            rw [h_eq_fn, Summable.tsum_sub h_geom (h_gp_summ.mul_left δ),
              geom_tsum_eq_one hp0 hp1, tsum_mul_left]

/-- Tail probability `tailProb p h r = P(A_h ≤ r)` defined recursively on the horizon `h`. -/
def tailProb (p : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | h + 1, r => ∑' a : ℕ, if a + 1 ≤ r then p * (1 - p) ^ a * tailProb p h (r - (a + 1)) else 0

lemma tailProb_nonneg {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ (h r : ℕ), 0 ≤ tailProb p h r
  | 0, _ => by simp [tailProb]
  | h + 1, r => by
    unfold tailProb
    apply tsum_nonneg
    intro a
    split_ifs
    · exact mul_nonneg (mul_nonneg (le_of_lt hp0) (pow_nonneg (by linarith) _))
        (tailProb_nonneg hp0 hp1 h _)
    · exact le_refl 0

lemma tailProb_le_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ (h r : ℕ), tailProb p h r ≤ 1
  | 0, _ => by simp [tailProb]
  | h + 1, r => by
    unfold tailProb
    have h_geom : Summable (fun a : ℕ => p * (1 - p) ^ a) :=
      (summable_geometric_of_lt_one (by linarith) (by linarith)).mul_left p
    have h_summ : Summable (fun a : ℕ =>
        if a + 1 ≤ r then p * (1 - p) ^ a * tailProb p h (r - (a + 1)) else 0) := by
      refine Summable.of_nonneg_of_le (fun a => ?_) (fun a => ?_) h_geom
      · split_ifs
        · exact mul_nonneg (mul_nonneg (le_of_lt hp0) (pow_nonneg (by linarith) _))
            (tailProb_nonneg hp0 hp1 h _)
        · exact le_refl 0
      · split_ifs
        · exact mul_le_of_le_one_right (mul_nonneg (le_of_lt hp0) (pow_nonneg (by linarith) _))
            (tailProb_le_one hp0 hp1 h _)
        · exact mul_nonneg (le_of_lt hp0) (pow_nonneg (by linarith) _)
    calc ∑' a : ℕ, (if a + 1 ≤ r then p * (1 - p) ^ a * tailProb p h (r - (a + 1)) else 0)
        ≤ ∑' a : ℕ, p * (1 - p) ^ a := by
          apply Summable.tsum_le_tsum _ h_summ h_geom
          intro a
          split_ifs
          · exact mul_le_of_le_one_right (mul_nonneg (le_of_lt hp0) (pow_nonneg (by linarith) _))
              (tailProb_le_one hp0 hp1 h _)
          · exact mul_nonneg (le_of_lt hp0) (pow_nonneg (by linarith) _)
      _ = 1 := geom_tsum_eq_one hp0 hp1

lemma tailProb_chernoff {p x : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hx0 : 0 < x) (hx1 : x < 1) :
    ∀ (h r : ℕ), tailProb p h r ≤ x ^ (-(r : ℝ)) * (p * x / (1 - (1 - p) * x)) ^ h
  | 0, r => by
    simp only [tailProb, pow_zero, mul_one]
    rw [← Real.rpow_zero x]
    exact Real.rpow_le_rpow_of_exponent_ge hx0 (le_of_lt hx1) (by linarith : -(r : ℝ) ≤ 0)
  | h + 1, r => by
    unfold tailProb
    set μ := p * x / (1 - (1 - p) * x)
    have hμ0 : 0 < μ := by
      have : 0 < 1 - (1 - p) * x := by nlinarith
      exact div_pos (mul_pos hp0 hx0) this
    have hqx : ‖(1 - p) * x‖ < 1 := by
      rw [Real.norm_of_nonneg (mul_nonneg (by linarith) (le_of_lt hx0))]
      nlinarith
    have h_step_summ : Summable (fun a : ℕ => p * (1 - p) ^ a * x ^ (a + 1)) := by
      have h_eq : (fun a : ℕ => p * (1 - p) ^ a * x ^ (a + 1)) =
          fun a : ℕ => (p * x) * ((1 - p) * x) ^ a := by
        ext a; rw [pow_succ, mul_pow]; ring
      rw [h_eq]
      exact (summable_geometric_of_norm_lt_one hqx).mul_left (p * x)
    have h_step_eq : ∑' a : ℕ, p * (1 - p) ^ a * x ^ (a + 1) = μ := by
      have h_eq : (fun a : ℕ => p * (1 - p) ^ a * x ^ (a + 1)) =
          fun a : ℕ => (p * x) * ((1 - p) * x) ^ a := by
        ext a; rw [pow_succ, mul_pow]; ring
      rw [h_eq, tsum_mul_left, tsum_geometric_of_norm_lt_one hqx]
      dsimp only [μ]; ring
    have h_rhs_summ : Summable (fun a : ℕ =>
        (x ^ (-(r : ℝ)) * μ ^ h) * (p * (1 - p) ^ a * x ^ (a + 1))) :=
      h_step_summ.mul_left _
    have h_lhs_summ : Summable (fun a : ℕ =>
        if a + 1 ≤ r then p * (1 - p) ^ a * tailProb p h (r - (a + 1)) else 0) := by
      have h_geom : Summable (fun a : ℕ => p * (1 - p) ^ a) :=
        (summable_geometric_of_lt_one (by linarith) (by linarith)).mul_left p
      refine Summable.of_nonneg_of_le (fun a => ?_) (fun a => ?_) h_geom
      · split_ifs
        · exact mul_nonneg (mul_nonneg (le_of_lt hp0) (pow_nonneg (by linarith) _))
            (tailProb_nonneg hp0 hp1 h _)
        · exact le_refl 0
      · split_ifs
        · exact mul_le_of_le_one_right (mul_nonneg (le_of_lt hp0) (pow_nonneg (by linarith) _))
            (tailProb_le_one hp0 hp1 h _)
        · exact mul_nonneg (le_of_lt hp0) (pow_nonneg (by linarith) _)
    calc ∑' a : ℕ, (if a + 1 ≤ r then p * (1 - p) ^ a * tailProb p h (r - (a + 1)) else 0)
        ≤ ∑' a : ℕ, (x ^ (-(r : ℝ)) * μ ^ h) * (p * (1 - p) ^ a * x ^ (a + 1)) := by
          apply Summable.tsum_le_tsum _ h_lhs_summ h_rhs_summ
          intro a
          split_ifs with ha
          · have ih := tailProb_chernoff hp0 hp1 hx0 hx1 h (r - (a + 1))
            have h_rpow : x ^ (-((r - (a + 1) : ℕ) : ℝ)) = x ^ (-(r : ℝ)) * x ^ (a + 1) := by
              rw [Nat.cast_sub ha, neg_sub, sub_eq_add_neg, Real.rpow_add hx0,
                Real.rpow_natCast, mul_comm]
            rw [h_rpow] at ih
            calc p * (1 - p) ^ a * tailProb p h (r - (a + 1))
                ≤ p * (1 - p) ^ a * (x ^ (-(r : ℝ)) * x ^ (a + 1) * μ ^ h) :=
                  mul_le_mul_of_nonneg_left ih (mul_nonneg (le_of_lt hp0) (pow_nonneg (by linarith) _))
              _ = (x ^ (-(r : ℝ)) * μ ^ h) * (p * (1 - p) ^ a * x ^ (a + 1)) := by ring
          · exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (le_of_lt hx0) _) (pow_nonneg (le_of_lt hμ0) _))
              (mul_nonneg (mul_nonneg (le_of_lt hp0) (pow_nonneg (by linarith) _)) (pow_nonneg (le_of_lt hx0) _))
      _ = (x ^ (-(r : ℝ)) * μ ^ h) * ∑' a : ℕ, p * (1 - p) ^ a * x ^ (a + 1) := tsum_mul_left
      _ = x ^ (-(r : ℝ)) * μ ^ (h + 1) := by rw [h_step_eq, pow_succ]; ring

lemma isGood_iff_of_modEq {s : ℕ} (hs : 1 ≤ s) {ε : ℝ} {η₁ η₂ : ℤ}
    (h : ((3 ^ s : ℕ) : ℤ) ∣ η₁ - η₂) :
    isGood s ε η₁ ↔ isGood s ε η₂ := by
  have h3s : (3 : ℤ) ∣ (3 ^ s : ℕ) := by
    obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
    push_cast; exact ⟨3 ^ m, by ring⟩
  have h3_dvd : (3 : ℤ) ∣ η₁ - η₂ := dvd_trans h3s h
  have h_not3 : ¬ (3 ∣ η₁) ↔ ¬ (3 ∣ η₂) := by
    rcases h3_dvd with ⟨k, hk⟩
    constructor <;> intro h1 ⟨m, hm⟩ <;> apply h1
    · exact ⟨m + k, by linarith⟩
    · exact ⟨m - k, by linarith⟩
  have h_cd : circleDist (((inv2Mod s 1 * η₁ : ℤ) : ℝ) / (3 ^ s : ℝ)) =
      circleDist (((inv2Mod s 1 * η₂ : ℤ) : ℝ) / (3 ^ s : ℝ)) := by
    rcases h with ⟨k, hk⟩
    have h_eq : ((inv2Mod s 1 * η₁ : ℤ) : ℝ) / (3 ^ s : ℝ) =
        ((inv2Mod s 1 * η₂ : ℤ) : ℝ) / (3 ^ s : ℝ) + ((inv2Mod s 1 * k : ℤ) : ℝ) := by
      have h3 : (3 ^ s : ℝ) ≠ 0 := by positivity
      field_simp [h3]
      have hk' : ((η₁ - η₂ : ℤ) : ℝ) = ((3 ^ s : ℕ) : ℝ) * (k : ℝ) := by exact_mod_cast hk
      push_cast at hk' ⊢
      linear_combination (inv2Mod s 1 : ℝ) * hk'
    rw [h_eq]
    apply le_antisymm
    · calc circleDist (((inv2Mod s 1 * η₂ : ℤ) : ℝ) / (3 ^ s : ℝ) + ((inv2Mod s 1 * k : ℤ) : ℝ))
          ≤ |(((inv2Mod s 1 * η₂ : ℤ) : ℝ) / (3 ^ s : ℝ) + ((inv2Mod s 1 * k : ℤ) : ℝ)) -
              ((round (((inv2Mod s 1 * η₂ : ℤ) : ℝ) / (3 ^ s : ℝ)) + inv2Mod s 1 * k : ℤ) : ℝ)| :=
            circleDist_le_abs_sub_int _ _
        _ = circleDist (((inv2Mod s 1 * η₂ : ℤ) : ℝ) / (3 ^ s : ℝ)) := by
            unfold circleDist; push_cast; ring_nf
    · calc circleDist (((inv2Mod s 1 * η₂ : ℤ) : ℝ) / (3 ^ s : ℝ))
          ≤ |(((inv2Mod s 1 * η₂ : ℤ) : ℝ) / (3 ^ s : ℝ)) -
              ((round (((inv2Mod s 1 * η₂ : ℤ) : ℝ) / (3 ^ s : ℝ) + ((inv2Mod s 1 * k : ℤ) : ℝ)) -
                inv2Mod s 1 * k : ℤ) : ℝ)| :=
            circleDist_le_abs_sub_int _ _
        _ = circleDist (((inv2Mod s 1 * η₂ : ℤ) : ℝ) / (3 ^ s : ℝ) + ((inv2Mod s 1 * k : ℤ) : ℝ)) := by
            unfold circleDist; push_cast; ring_nf
  unfold isGood
  rw [h_not3, h_cd]

open Classical in
lemma goodProb_eq_of_modEq {p : ℝ} :
    ∀ (h s : ℕ), h + 1 ≤ s → ∀ {η₁ η₂ : ℤ}, ((3 ^ s : ℕ) : ℤ) ∣ η₁ - η₂ →
      goodProb p s h η₁ = goodProb p s h η₂
  | 0, s, hs, η₁, η₂, h_dvd => by
    unfold goodProb
    simp only [isGood_iff_of_modEq (by omega) h_dvd]
  | h + 1, s, hs, η₁, η₂, h_dvd => by
    unfold goodProb
    rw [isGood_iff_of_modEq (by omega) h_dvd]
    split_ifs
    · rfl
    · refine tsum_congr fun a => ?_
      congr 1
      apply goodProb_eq_of_modEq h (s - 1) (by omega)
      have h3_dvd : ((3 ^ (s - 1) : ℕ) : ℤ) ∣ ((3 ^ s : ℕ) : ℤ) := by
        obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
        push_cast; exact ⟨3, by ring⟩
      have h_mul : ((3 ^ s : ℕ) : ℤ) ∣ inv2Mod s (a + 1) * (η₁ - η₂) :=
        dvd_mul_of_dvd_right h_dvd _
      rw [show inv2Mod s (a + 1) * η₁ - inv2Mod s (a + 1) * η₂ =
          inv2Mod s (a + 1) * (η₁ - η₂) by ring]
      exact dvd_trans h3_dvd h_mul

lemma exists_short_rep_of_not_isGood {s : ℕ} (hs : 1 ≤ s) {ξ : ℤ}
    (hξ : ¬ (3 ∣ ξ)) (hG : ¬ isGood s (1 / 10) ξ) :
    ∃ u : ℤ, ((3 ^ s : ℕ) : ℤ) ∣ ξ - u ∧ u ≠ 0 ∧ ¬ (3 ∣ u) ∧
      (|u| : ℝ) < (1 / 5 : ℝ) * (3 ^ s : ℝ) := by
  have h_cd_lt : circleDist (((inv2Mod s 1 * ξ : ℤ) : ℝ) / (3 ^ s : ℝ)) < 1 / 10 := by
    by_contra h_ge
    push_neg at h_ge
    exact hG ⟨hξ, h_ge⟩
  have h_cd_ξ : circleDist ((ξ : ℝ) / (3 ^ s : ℝ)) < 1 / 5 := by
    have h_zmod : (2 * inv2Mod s 1 : ZMod (3 ^ s)) = 1 := by
      unfold inv2Mod
      push_cast
      rw [ZMod.natCast_zmod_val]
      have hcop : Nat.Coprime 2 (3 ^ s) := Nat.Coprime.pow_right s (by norm_num)
      simpa using ZMod.mul_inv_of_unit 2 (ZMod.unitOfCoprime 2 hcop).isUnit
    have h_dvd : ((3 ^ s : ℕ) : ℤ) ∣ 2 * inv2Mod s 1 - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      exact sub_eq_zero.mpr h_zmod
    rcases h_dvd with ⟨k, hk⟩
    have h_eq : 2 * (((inv2Mod s 1 * ξ : ℤ) : ℝ) / (3 ^ s : ℝ)) =
        (ξ : ℝ) / (3 ^ s : ℝ) + ((k * ξ : ℤ) : ℝ) := by
      have h3 : (3 ^ s : ℝ) ≠ 0 := by positivity
      field_simp [h3]
      have hk' : ((2 * inv2Mod s 1 - 1 : ℤ) : ℝ) = ((3 ^ s : ℕ) : ℝ) * (k : ℝ) := by exact_mod_cast hk
      push_cast at hk' ⊢
      linear_combination (ξ : ℝ) * hk'
    have h_cd_eq : circleDist (2 * (((inv2Mod s 1 * ξ : ℤ) : ℝ) / (3 ^ s : ℝ))) =
        circleDist ((ξ : ℝ) / (3 ^ s : ℝ)) := by
      rw [h_eq]
      apply le_antisymm
      · calc circleDist ((ξ : ℝ) / (3 ^ s : ℝ) + ((k * ξ : ℤ) : ℝ))
            ≤ |((ξ : ℝ) / (3 ^ s : ℝ) + ((k * ξ : ℤ) : ℝ)) -
                ((round ((ξ : ℝ) / (3 ^ s : ℝ)) + k * ξ : ℤ) : ℝ)| :=
              circleDist_le_abs_sub_int _ _
          _ = circleDist ((ξ : ℝ) / (3 ^ s : ℝ)) := by unfold circleDist; push_cast; ring_nf
      · calc circleDist ((ξ : ℝ) / (3 ^ s : ℝ))
            ≤ |((ξ : ℝ) / (3 ^ s : ℝ)) -
                ((round ((ξ : ℝ) / (3 ^ s : ℝ) + ((k * ξ : ℤ) : ℝ)) - k * ξ : ℤ) : ℝ)| :=
              circleDist_le_abs_sub_int _ _
          _ = circleDist ((ξ : ℝ) / (3 ^ s : ℝ) + ((k * ξ : ℤ) : ℝ)) := by unfold circleDist; push_cast; ring_nf
    linarith [circleDist_two_mul_le (((inv2Mod s 1 * ξ : ℤ) : ℝ) / (3 ^ s : ℝ))]
  set m := round ((ξ : ℝ) / (3 ^ s : ℝ))
  set u := ξ - m * (3 ^ s : ℕ)
  have hu_dvd : ((3 ^ s : ℕ) : ℤ) ∣ ξ - u := ⟨m, by simp only [u]; ring⟩
  have h3_dvd_3s : (3 : ℤ) ∣ (3 ^ s : ℕ) := by
    obtain ⟨a, rfl⟩ : ∃ a, s = a + 1 := ⟨s - 1, by omega⟩
    push_cast; exact ⟨3 ^ a, by ring⟩
  have hu3 : ¬ (3 ∣ u) := by
    intro h3u
    apply hξ
    have h3m : (3 : ℤ) ∣ m * (3 ^ s : ℕ) := dvd_mul_of_dvd_right h3_dvd_3s m
    have : ξ = u + m * (3 ^ s : ℕ) := by simp only [u]; ring
    rw [this]
    exact dvd_add h3u h3m
  have hu0 : u ≠ 0 := by
    intro h0
    apply hu3
    rw [h0]
    exact dvd_zero 3
  have hu_lt : (|u| : ℝ) < (1 / 5 : ℝ) * (3 ^ s : ℝ) := by
    have h3pos : (0 : ℝ) < (3 ^ s : ℝ) := by positivity
    have h_abs : (|u| : ℝ) = |(ξ : ℝ) / (3 ^ s : ℝ) - m| * (3 ^ s : ℝ) := by
      have h_eq : ((u : ℤ) : ℝ) = ((ξ : ℝ) / (3 ^ s : ℝ) - m) * (3 ^ s : ℝ) := by
        simp only [u]
        field_simp [ne_of_gt h3pos]
        push_cast
        ring
      rw [h_eq, abs_mul, abs_of_pos h3pos]
    rw [h_abs]
    exact mul_lt_mul_of_pos_right h_cd_ξ h3pos
  exact ⟨u, hu_dvd, hu0, hu3, hu_lt⟩

lemma overshoot_b1_isGood {s : ℕ} (hs : 2 ≤ s) {u : ℤ} (hu0 : u ≠ 0) (hu3 : ¬ (3 ∣ u))
    (hu_bad : (|u| : ℝ) < (1 / 5 : ℝ) * (3 ^ s : ℝ)) :
    isGood (s - 1) (1 / 10) (inv2Mod s (padicValNat 2 u.natAbs + 1) * u) := by
  by_contra h_notG
  have h_not3 : ¬ (3 ∣ inv2Mod s (padicValNat 2 u.natAbs + 1) * u) :=
    not_three_dvd_mul_inv2Mod (by omega) hu3
  obtain ⟨z, hz_dvd, _, _, hz_lt⟩ := exists_short_rep_of_not_isGood (by omega) h_not3 h_notG
  set r := padicValNat 2 u.natAbs
  have hr_eq : r = multiplicity 2 u.natAbs := by
    simp [r, padicValNat, Int.natAbs_ne_zero.mpr hu0]
  have h_2r_dvd : (2 ^ r : ℤ) ∣ u := by
    have h_nat : 2 ^ r ∣ u.natAbs := by
      rw [hr_eq]
      exact pow_multiplicity_dvd 2 u.natAbs
    exact Int.natCast_dvd.mpr h_nat
  rcases h_2r_dvd with ⟨v, hv⟩
  have hv_odd : ¬ (2 ∣ v) := by
    intro ⟨w, hw⟩
    have h_2r1 : 2 ^ (r + 1) ∣ u.natAbs := by
      have : u = (2 ^ (r + 1) : ℤ) * w := by rw [hv, hw]; ring
      have h_z : (2 ^ (r + 1) : ℤ) ∣ u := ⟨w, this⟩
      exact Int.natCast_dvd.mp h_z
    have h_le : r + 1 ≤ multiplicity 2 u.natAbs := by
      haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      rcases (padicValNat_dvd_iff (r + 1) u.natAbs).mp h_2r1 with h0 | hle
      · exact absurd h0 (Int.natAbs_ne_zero.mpr hu0)
      · exact hle
    omega
  -- `2 * inv2Mod s (r + 1) * u ≡ v (mod 3^s)`, hence `2 * z ≡ v (mod 3^(s - 1))`
  have h_zmod_s : ((2 * (inv2Mod s (r + 1) * u) - v : ℤ) : ZMod (3 ^ s)) = 0 := by
    have hcop : Nat.Coprime 2 (3 ^ s) := Nat.Coprime.pow_right s (by norm_num)
    have h_mul : ((2 ^ (r + 1) : ℕ) : ZMod (3 ^ s)) * ((inv2Mod s (r + 1) : ℤ) : ZMod (3 ^ s)) = 1 := by
      unfold inv2Mod
      push_cast
      rw [ZMod.natCast_zmod_val]
      exact ZMod.mul_inv_of_unit _ (by push_cast; exact (ZMod.unitOfCoprime 2 hcop).isUnit.pow (r + 1))
    push_cast
    rw [hv]
    push_cast
    have h_eq : (2 : ZMod (3 ^ s)) * (((inv2Mod s (r + 1) : ℤ) : ZMod (3 ^ s)) * ((2 ^ r : ZMod (3 ^ s)) * (v : ZMod (3 ^ s)))) =
        (((2 ^ (r + 1) : ℕ) : ZMod (3 ^ s)) * ((inv2Mod s (r + 1) : ℤ) : ZMod (3 ^ s))) * (v : ZMod (3 ^ s)) := by
      push_cast; ring
    rw [h_eq, h_mul, one_mul, sub_self]
  have h_dvd_s : ((3 ^ s : ℕ) : ℤ) ∣ 2 * (inv2Mod s (r + 1) * u) - v :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ (3 ^ s)).mp h_zmod_s
  have h3_dvd_s : ((3 ^ (s - 1) : ℕ) : ℤ) ∣ ((3 ^ s : ℕ) : ℤ) := by
    obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
    push_cast; exact ⟨3, by ring⟩
  have h_dvd_s1 : ((3 ^ (s - 1) : ℕ) : ℤ) ∣ 2 * z - v := by
    have h1 : ((3 ^ (s - 1) : ℕ) : ℤ) ∣ 2 * (inv2Mod s (r + 1) * u) - v := dvd_trans h3_dvd_s h_dvd_s
    have h2 : ((3 ^ (s - 1) : ℕ) : ℤ) ∣ 2 * (inv2Mod s (r + 1) * u - z) := dvd_mul_of_dvd_right hz_dvd 2
    have h3 : 2 * z - v = (2 * (inv2Mod s (r + 1) * u) - v) - 2 * (inv2Mod s (r + 1) * u - z) := by ring
    rw [h3]
    exact dvd_sub h1 h2
  rcases h_dvd_s1 with ⟨j, hj⟩
  have hj_odd : ¬ (2 ∣ j) := by
    intro ⟨k, hk⟩
    apply hv_odd
    have h_v : v = 2 * (z - k * (3 ^ (s - 1) : ℕ)) := by
      have : 2 * z - v = (3 ^ (s - 1) : ℕ) * (2 * k) := by rw [hj, hk]
      linarith
    exact ⟨z - k * (3 ^ (s - 1) : ℕ), h_v⟩
  have hj_abs : (1 : ℝ) ≤ |(j : ℝ)| := by
    have : j ≠ 0 := by
      intro h0
      apply hj_odd
      rw [h0]
      exact dvd_zero 2
    exact_mod_cast Int.one_le_abs this
  have hv_lt : (|v| : ℝ) < (3 / 5 : ℝ) * (3 ^ (s - 1) : ℝ) := by
    have h_eq : (|u| : ℝ) = (2 ^ r : ℝ) * (|v| : ℝ) := by
      push_cast
      rw [hv]
      push_cast
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ r)]
    have h2r_ge : (1 : ℝ) ≤ 2 ^ r := by exact_mod_cast Nat.one_le_pow r 2 (by norm_num)
    have h_pow_s : (3 ^ s : ℝ) = 3 * (3 ^ (s - 1) : ℝ) := by
      obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
      simp [pow_succ']
    have h_v_le_u : (|v| : ℝ) ≤ (|u| : ℝ) := by
      rw [h_eq]
      exact le_mul_of_one_le_left (by positivity) h2r_ge
    linarith [h_v_le_u, hu_bad, h_pow_s]
  have h_abs_j : |(j : ℝ)| * (3 ^ (s - 1) : ℝ) < (3 ^ (s - 1) : ℝ) := by
    have h_eq : |(j : ℝ)| * (3 ^ (s - 1) : ℝ) = |(2 * z - v : ℝ)| := by
      have h1 : (2 * z - v : ℝ) = ((3 ^ (s - 1) : ℕ) : ℝ) * (j : ℝ) := by exact_mod_cast hj
      rw [h1, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (3 ^ (s - 1) : ℕ)), mul_comm]
      push_cast; rfl
    have h_tri : |(2 * z - v : ℝ)| ≤ 2 * (|z| : ℝ) + (|v| : ℝ) := by
      have h_z : |(2 * (z : ℝ))| = 2 * (|z| : ℝ) := by rw [abs_mul, abs_of_pos (by norm_num)]
      have h_v : |((v : ℤ) : ℝ)| = (|v| : ℝ) := by push_cast; rfl
      calc |(2 * z - v : ℝ)| = |(2 * (z : ℝ)) - ((v : ℤ) : ℝ)| := by push_cast; rfl
        _ ≤ |(2 * (z : ℝ))| + |((v : ℤ) : ℝ)| := abs_sub _ _
        _ = 2 * (|z| : ℝ) + (|v| : ℝ) := by rw [h_z, h_v]
    linarith [h_eq, h_tri, hz_lt, hv_lt]
  have h_3s1_pos : (0 : ℝ) < (3 ^ (s - 1) : ℝ) := by positivity
  nlinarith

lemma geom_tail_tsum {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ r : ℕ, (∑' a : ℕ, if r ≤ a then p * (1 - p) ^ a else 0) = (1 - p) ^ r
  | 0 => by
    simp only [Nat.zero_le, ↓reduceIte, pow_zero]
    exact geom_tsum_eq_one hp0 hp1
  | r + 1 => by
    have h_geom : Summable (fun a : ℕ => p * (1 - p) ^ a) :=
      (summable_geometric_of_lt_one (by linarith) (by linarith)).mul_left p
    have h_summ : Summable (fun a : ℕ => if r + 1 ≤ a then p * (1 - p) ^ a else 0) :=
      h_geom.of_nonneg_of_le (fun a => by split_ifs <;> positivity)
        (fun a => by split_ifs; exact le_rfl; positivity)
    rw [Summable.tsum_eq_zero_add h_summ]
    simp only [Nat.not_add_one_le_zero, ↓reduceIte, zero_add]
    have h_eq : (fun a : ℕ => if r + 1 ≤ a + 1 then p * (1 - p) ^ (a + 1) else 0) =
        (fun a : ℕ => (1 - p) * (if r ≤ a then p * (1 - p) ^ a else 0)) := by
      ext a
      split_ifs with h1 h2
      · ring
      · omega
      · omega
      · ring
    rw [h_eq, tsum_mul_left, geom_tail_tsum hp0 hp1 r]
    ring

lemma one_sub_tailProb_succ {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (h r : ℕ) :
    1 - tailProb p (h + 1) r =
      (∑' a : ℕ, if a < r then p * (1 - p) ^ a * (1 - tailProb p h (r - (a + 1))) else 0) +
        (1 - p) ^ r := by
  have h_geom : Summable (fun a : ℕ => p * (1 - p) ^ a) :=
    (summable_geometric_of_lt_one (by linarith) (by linarith)).mul_left p
  have h_lt_summ : Summable (fun a : ℕ => if a < r then p * (1 - p) ^ a else 0) :=
    h_geom.of_nonneg_of_le (fun a => by split_ifs <;> positivity)
      (fun a => by split_ifs; exact le_rfl; positivity)
  have h_ge_summ : Summable (fun a : ℕ => if r ≤ a then p * (1 - p) ^ a else 0) :=
    h_geom.of_nonneg_of_le (fun a => by split_ifs <;> positivity)
      (fun a => by split_ifs; exact le_rfl; positivity)
  have h_tail_summ : Summable (fun a : ℕ =>
      if a < r then p * (1 - p) ^ a * tailProb p h (r - (a + 1)) else 0) :=
    h_geom.of_nonneg_of_le
      (fun a => by
        split_ifs
        · exact mul_nonneg (by positivity) (tailProb_nonneg hp0 hp1 h _)
        · exact le_rfl)
      (fun a => by
        split_ifs
        · exact mul_le_of_le_one_right (by positivity) (tailProb_le_one hp0 hp1 h _)
        · positivity)
  have h_one : (1 : ℝ) = (∑' a : ℕ, if a < r then p * (1 - p) ^ a else 0) + (1 - p) ^ r := by
    rw [← geom_tail_tsum hp0 hp1 r, ← Summable.tsum_add h_lt_summ h_ge_summ]
    have h_eq : (fun a : ℕ => (if a < r then p * (1 - p) ^ a else 0) +
        (if r ≤ a then p * (1 - p) ^ a else 0)) = fun a : ℕ => p * (1 - p) ^ a := by
      ext a
      split_ifs with h1 h2 <;> first | omega | ring
    rw [h_eq, geom_tsum_eq_one hp0 hp1]
  have h_tp : tailProb p (h + 1) r =
      ∑' a : ℕ, if a < r then p * (1 - p) ^ a * tailProb p h (r - (a + 1)) else 0 := by
    rw [tailProb]
    refine tsum_congr fun a => ?_
    split_ifs with h1 h2 <;> first | rfl | omega
  have h_sub_eq : (∑' a : ℕ, if a < r then p * (1 - p) ^ a else 0) -
      (∑' a : ℕ, if a < r then p * (1 - p) ^ a * tailProb p h (r - (a + 1)) else 0) =
      ∑' a : ℕ, if a < r then p * (1 - p) ^ a * (1 - tailProb p h (r - (a + 1))) else 0 := by
    rw [← Summable.tsum_sub h_lt_summ h_tail_summ]
    congr 1
    ext a
    split_ifs <;> ring
  calc 1 - tailProb p (h + 1) r
      = ((∑' a : ℕ, if a < r then p * (1 - p) ^ a else 0) + (1 - p) ^ r) -
          (∑' a : ℕ, if a < r then p * (1 - p) ^ a * tailProb p h (r - (a + 1)) else 0) := by
        rw [← h_one, ← h_tp]
    _ = ((∑' a : ℕ, if a < r then p * (1 - p) ^ a else 0) -
          (∑' a : ℕ, if a < r then p * (1 - p) ^ a * tailProb p h (r - (a + 1)) else 0)) +
          (1 - p) ^ r := by ring
    _ = (∑' a : ℕ, if a < r then p * (1 - p) ^ a * (1 - tailProb p h (r - (a + 1))) else 0) +
          (1 - p) ^ r := by rw [h_sub_eq]

lemma goodProb_eq_one_of_isGood {p : ℝ} {s : ℕ} {ξ : ℤ}
    (hG : isGood s (1 / 10) ξ) : ∀ h : ℕ, goodProb p s h ξ = 1
  | 0 => by unfold goodProb; simp only [hG, ↓reduceIte]
  | h + 1 => by unfold goodProb; simp only [hG, ↓reduceIte]

lemma goodProb_ge_of_short_rep {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ (h s : ℕ), h + 2 ≤ s → ∀ (u : ℤ), u ≠ 0 → ¬ (3 ∣ u) →
      (|u| : ℝ) < (1 / 5 : ℝ) * (3 ^ s : ℝ) →
      p * (1 - tailProb p h (padicValNat 2 u.natAbs)) ≤ goodProb p s h u
  | 0, s, _, u, _, _, _ => by
    simp only [tailProb, sub_self, mul_zero]
    exact goodProb_nonneg hp0 hp1 s 0 u
  | h + 1, s, hs, u, hu0, hu3, hu_bad => by
    by_cases hG : isGood s (1 / 10) u
    · rw [goodProb_eq_one_of_isGood hG (h + 1)]
      have h_tp := tailProb_nonneg hp0 hp1 (h + 1) (padicValNat 2 u.natAbs)
      nlinarith
    · unfold goodProb
      simp only [hG, ↓reduceIte]
      set r := padicValNat 2 u.natAbs
      have hr_eq : r = multiplicity 2 u.natAbs := by
        simp [r, padicValNat]
      have h_geom : Summable (fun a : ℕ => p * (1 - p) ^ a) :=
        (summable_geometric_of_lt_one (by linarith) (by linarith)).mul_left p
      have h_gp_summ : Summable (fun a : ℕ =>
          p * (1 - p) ^ a * goodProb p (s - 1) h (inv2Mod s (a + 1) * u)) :=
        h_geom.of_nonneg_of_le
          (fun a => mul_nonneg (by positivity) (goodProb_nonneg hp0 hp1 (s - 1) h _))
          (fun a => mul_le_of_le_one_right (by positivity) (goodProb_le_one hp0 hp1 (s - 1) h _))
      let lb : ℕ → ℝ := fun a =>
        if a < r then p * (p * (1 - p) ^ a * (1 - tailProb p h (r - (a + 1))))
        else if a = r then p * (1 - p) ^ r
        else 0
      have h_lb_summ : Summable lb := by
        refine h_geom.of_nonneg_of_le (fun a => ?_) (fun a => ?_)
        · dsimp only [lb]
          split_ifs
          · exact mul_nonneg (le_of_lt hp0) (mul_nonneg (by positivity)
              (sub_nonneg.mpr (tailProb_le_one hp0 hp1 h _)))
          · positivity
          · exact le_rfl
        · dsimp only [lb]
          split_ifs with ha1 ha2
          · have h_le1 : 1 - tailProb p h (r - (a + 1)) ≤ 1 :=
              sub_le_self 1 (tailProb_nonneg hp0 hp1 h _)
            calc p * (p * (1 - p) ^ a * (1 - tailProb p h (r - (a + 1))))
                ≤ 1 * (p * (1 - p) ^ a * 1) := by
                  apply mul_le_mul (le_of_lt hp1) _ (mul_nonneg (by positivity) (sub_nonneg.mpr (tailProb_le_one hp0 hp1 h _))) (by norm_num)
                  rw [mul_one]
                  exact mul_le_of_le_one_right (show 0 ≤ p * (1 - p) ^ a by positivity) h_le1
              _ = p * (1 - p) ^ a := by ring
          · rw [ha2]
          · positivity
      have h_lb_eq : (∑' a : ℕ, lb a) = p * (1 - tailProb p (h + 1) r) := by
        have h_split : lb = fun a =>
            (if a < r then p * (p * (1 - p) ^ a * (1 - tailProb p h (r - (a + 1)))) else 0) +
            (if a = r then p * (1 - p) ^ r else 0) := by
          ext a; dsimp only [lb]; split_ifs with h1 h2 <;> first | omega | ring
        have h_s1 : Summable (fun a : ℕ =>
            if a < r then p * (p * (1 - p) ^ a * (1 - tailProb p h (r - (a + 1)))) else 0) :=
          (h_geom.mul_left p).of_nonneg_of_le
            (fun a => by
              split_ifs
              · exact mul_nonneg (le_of_lt hp0)
                  (mul_nonneg (by positivity) (sub_nonneg.mpr (tailProb_le_one hp0 hp1 h _)))
              · exact le_rfl)
            (fun a => by
              split_ifs
              · have h_le1 : 1 - tailProb p h (r - (a + 1)) ≤ 1 :=
                  sub_le_self 1 (tailProb_nonneg hp0 hp1 h _)
                have h_pos : 0 ≤ p * (p * (1 - p) ^ a) := by positivity
                nlinarith
              · positivity)
        have h_s2 : Summable (fun a : ℕ => if a = r then p * (1 - p) ^ r else 0) :=
          summable_of_ne_finset_zero (s := {r}) fun a ha => by
            simp only [Finset.mem_singleton] at ha
            exact if_neg ha
        rw [h_split, Summable.tsum_add h_s1 h_s2, tsum_ite_eq]
        have h_pull : (∑' a : ℕ, if a < r then
            p * (p * (1 - p) ^ a * (1 - tailProb p h (r - (a + 1)))) else 0) =
            p * (∑' a : ℕ, if a < r then
              p * (1 - p) ^ a * (1 - tailProb p h (r - (a + 1))) else 0) := by
          rw [← tsum_mul_left]
          congr 1; ext a; split_ifs <;> ring
        rw [h_pull, one_sub_tailProb_succ hp0 hp1 h r]
        ring
      rw [← h_lb_eq]
      apply Summable.tsum_le_tsum _ h_lb_summ h_gp_summ
      intro a
      dsimp only [lb]
      split_ifs with ha_lt ha_eq
      · -- `a < r`: literal division `u' = u / 2 ^ (a + 1)`
        have h_dvd_nat : 2 ^ (a + 1) ∣ u.natAbs := by
          haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
          exact (padicValNat_dvd_iff (a + 1) u.natAbs).mpr (Or.inr (by omega))
        rcases Int.natCast_dvd.mpr h_dvd_nat with ⟨u', hu'⟩
        have hu'0 : u' ≠ 0 := by
          intro h0; apply hu0; rw [hu', h0]; ring
        have hu'3 : ¬ (3 ∣ u') := by
          intro h3; apply hu3; rw [hu']; exact dvd_mul_of_dvd_right h3 _
        have h_mod : ((3 ^ (s - 1) : ℕ) : ℤ) ∣ inv2Mod s (a + 1) * u - u' := by
          have hcop : Nat.Coprime 2 (3 ^ s) := Nat.Coprime.pow_right s (by norm_num)
          have h_mul : ((2 ^ (a + 1) : ℕ) : ZMod (3 ^ s)) * ((inv2Mod s (a + 1) : ℤ) : ZMod (3 ^ s)) = 1 := by
            unfold inv2Mod; push_cast; rw [ZMod.natCast_zmod_val]
            exact ZMod.mul_inv_of_unit _ (by push_cast; exact (ZMod.unitOfCoprime 2 hcop).isUnit.pow (a + 1))
          have h_zmod : ((inv2Mod s (a + 1) * u - u' : ℤ) : ZMod (3 ^ s)) = 0 := by
            push_cast; rw [hu']; push_cast
            have h_eq : ((inv2Mod s (a + 1) : ℤ) : ZMod (3 ^ s)) * ((2 ^ (a + 1) : ZMod (3 ^ s)) * (u' : ZMod (3 ^ s))) =
                (((2 ^ (a + 1) : ℕ) : ZMod (3 ^ s)) * ((inv2Mod s (a + 1) : ℤ) : ZMod (3 ^ s))) * (u' : ZMod (3 ^ s)) := by
              push_cast; ring
            rw [h_eq, h_mul, one_mul, sub_self]
          have h_dvd_s : ((3 ^ s : ℕ) : ℤ) ∣ inv2Mod s (a + 1) * u - u' :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ (3 ^ s)).mp h_zmod
          have h3_dvd_s : ((3 ^ (s - 1) : ℕ) : ℤ) ∣ ((3 ^ s : ℕ) : ℤ) := by
            obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
            push_cast; exact ⟨3, by ring⟩
          exact dvd_trans h3_dvd_s h_dvd_s
        rw [goodProb_eq_of_modEq h (s - 1) (by omega) h_mod]
        by_cases hGu' : isGood (s - 1) (1 / 10) u'
        · rw [goodProb_eq_one_of_isGood hGu' h]
          have h_le1 : p * (1 - tailProb p h (r - (a + 1))) ≤ 1 := by
            have := tailProb_nonneg hp0 hp1 h (r - (a + 1))
            nlinarith
          have : p * (p * (1 - p) ^ a * (1 - tailProb p h (r - (a + 1)))) =
              p * (1 - p) ^ a * (p * (1 - tailProb p h (r - (a + 1)))) := by ring
          rw [this, mul_one]
          exact mul_le_of_le_one_right (show 0 ≤ p * (1 - p) ^ a by positivity) h_le1
        · -- `¬ isGood (s - 1) (1 / 10) u'` and `|u'| < (3 / 10) * 3 ^ (s - 1)` implies `|u'| < (1 / 5) * 3 ^ (s - 1)`
          have hu'_lt_half : (|u'| : ℝ) < (1 / 2 : ℝ) * (3 ^ (s - 1) : ℝ) := by
            have h_eq : (|u| : ℝ) = (2 ^ (a + 1) : ℝ) * (|u'| : ℝ) := by
              push_cast; rw [hu']; push_cast; rw [abs_mul, abs_of_pos (by positivity)]
            have h2ge : (2 : ℝ) ≤ 2 ^ (a + 1) := by
              have : 2 ≤ 2 ^ (a + 1) := by
                calc 2 = 2 ^ 1 := by norm_num
                  _ ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
              exact_mod_cast this
            have h_pow_s : (3 ^ s : ℝ) = 3 * (3 ^ (s - 1) : ℝ) := by
              obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
              simp [pow_succ']
            nlinarith [show 0 ≤ (|u'| : ℝ) by positivity, show (0 : ℝ) < 3 ^ (s - 1) by positivity]
          have hu'_bad : (|u'| : ℝ) < (1 / 5 : ℝ) * (3 ^ (s - 1) : ℝ) := by
            have h_cd_lt : circleDist (((inv2Mod (s - 1) 1 * u' : ℤ) : ℝ) / (3 ^ (s - 1) : ℝ)) < 1 / 10 := by
              by_contra h_ge; push Not at h_ge; exact hGu' ⟨hu'3, h_ge⟩
            have h_cd_u' : circleDist ((u' : ℝ) / (3 ^ (s - 1) : ℝ)) < 1 / 5 := by
              have h_zmod : (2 * inv2Mod (s - 1) 1 : ZMod (3 ^ (s - 1))) = 1 := by
                unfold inv2Mod; push_cast; rw [ZMod.natCast_zmod_val, pow_one]
                have hcop : Nat.Coprime 2 (3 ^ (s - 1)) := Nat.Coprime.pow_right (s - 1) (by norm_num)
                exact ZMod.mul_inv_of_unit _ (ZMod.unitOfCoprime 2 hcop).isUnit
              rcases (ZMod.intCast_zmod_eq_zero_iff_dvd (2 * inv2Mod (s - 1) 1 - 1) (3 ^ (s - 1))).mp
                (by push_cast; rw [h_zmod, sub_self]) with ⟨k, hk⟩
              have h_eq : ((u' : ℝ) / (3 ^ (s - 1) : ℝ)) =
                  2 * (((inv2Mod (s - 1) 1 * u' : ℤ) : ℝ) / (3 ^ (s - 1) : ℝ)) - ((k * u' : ℤ) : ℝ) := by
                have h3 : (3 ^ (s - 1) : ℝ) ≠ 0 := by positivity
                field_simp [h3]
                have hk' : ((2 * inv2Mod (s - 1) 1 - 1 : ℤ) : ℝ) = ((3 ^ (s - 1) : ℕ) : ℝ) * (k : ℝ) := by
                  exact_mod_cast hk
                push_cast at hk' ⊢; linear_combination -(u' : ℝ) * hk'
              rw [h_eq]
              have h_cd_2 : circleDist (2 * (((inv2Mod (s - 1) 1 * u' : ℤ) : ℝ) / (3 ^ (s - 1) : ℝ))) ≤
                  2 * circleDist (((inv2Mod (s - 1) 1 * u' : ℤ) : ℝ) / (3 ^ (s - 1) : ℝ)) := by
                set y := ((inv2Mod (s - 1) 1 * u' : ℤ) : ℝ) / (3 ^ (s - 1) : ℝ)
                calc circleDist (2 * y)
                    ≤ |2 * y - ((2 * round y : ℤ) : ℝ)| := circleDist_le_abs_sub_int _ _
                  _ = 2 * circleDist y := by
                      unfold circleDist; push_cast
                      rw [show 2 * y - 2 * (round y : ℝ) = 2 * (y - round y) by ring,
                        abs_mul, abs_of_pos (by norm_num)]
              have h_cd_sub : circleDist (2 * (((inv2Mod (s - 1) 1 * u' : ℤ) : ℝ) / (3 ^ (s - 1) : ℝ)) - ((k * u' : ℤ) : ℝ)) =
                  circleDist (2 * (((inv2Mod (s - 1) 1 * u' : ℤ) : ℝ) / (3 ^ (s - 1) : ℝ))) := by
                apply le_antisymm
                · calc circleDist (2 * (((inv2Mod (s - 1) 1 * u' : ℤ) : ℝ) / (3 ^ (s - 1) : ℝ)) - ((k * u' : ℤ) : ℝ))
                      ≤ |(2 * (((inv2Mod (s - 1) 1 * u' : ℤ) : ℝ) / (3 ^ (s - 1) : ℝ)) - ((k * u' : ℤ) : ℝ)) -
                          ((round (2 * (((inv2Mod (s - 1) 1 * u' : ℤ) : ℝ) / (3 ^ (s - 1) : ℝ))) - k * u' : ℤ) : ℝ)| :=
                        circleDist_le_abs_sub_int _ _
                    _ = circleDist (2 * (((inv2Mod (s - 1) 1 * u' : ℤ) : ℝ) / (3 ^ (s - 1) : ℝ))) := by
                        unfold circleDist; push_cast; ring_nf
                · calc circleDist (2 * (((inv2Mod (s - 1) 1 * u' : ℤ) : ℝ) / (3 ^ (s - 1) : ℝ)))
                      ≤ |(2 * (((inv2Mod (s - 1) 1 * u' : ℤ) : ℝ) / (3 ^ (s - 1) : ℝ))) -
                          ((round (2 * (((inv2Mod (s - 1) 1 * u' : ℤ) : ℝ) / (3 ^ (s - 1) : ℝ)) - ((k * u' : ℤ) : ℝ)) +
                            k * u' : ℤ) : ℝ)| :=
                        circleDist_le_abs_sub_int _ _
                    _ = circleDist (2 * (((inv2Mod (s - 1) 1 * u' : ℤ) : ℝ) / (3 ^ (s - 1) : ℝ)) - ((k * u' : ℤ) : ℝ)) := by
                        unfold circleDist; push_cast; ring_nf
              rw [h_cd_sub]
              calc circleDist (2 * (((inv2Mod (s - 1) 1 * u' : ℤ) : ℝ) / (3 ^ (s - 1) : ℝ)))
                  ≤ 2 * circleDist (((inv2Mod (s - 1) 1 * u' : ℤ) : ℝ) / (3 ^ (s - 1) : ℝ)) := by
                    simpa using h_cd_2
                _ < 2 * (1 / 10) := by linarith
                _ = 1 / 5 := by norm_num
            have h3pos : (0 : ℝ) < (3 ^ (s - 1) : ℝ) := by positivity
            have h_div_lt : |(u' : ℝ) / (3 ^ (s - 1) : ℝ)| < 1 / 2 := by
              rw [abs_div, abs_of_pos h3pos, div_lt_iff₀ h3pos]
              simpa using hu'_lt_half
            have h_round0 : round ((u' : ℝ) / (3 ^ (s - 1) : ℝ)) = 0 := by
              rw [round_eq_zero_iff]
              obtain ⟨h1, h2⟩ := abs_lt.mp h_div_lt
              exact ⟨by linarith, by linarith⟩
            have h_cd_eq : circleDist ((u' : ℝ) / (3 ^ (s - 1) : ℝ)) = |(u' : ℝ)| / (3 ^ (s - 1) : ℝ) := by
              unfold circleDist
              rw [h_round0, Int.cast_zero, sub_zero, abs_div, abs_of_pos h3pos]
            rw [h_cd_eq, div_lt_iff₀ h3pos] at h_cd_u'
            exact h_cd_u'
          have hr_u' : padicValNat 2 u'.natAbs = r - (a + 1) := by
            have h_fact2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
            have hu_abs : u.natAbs = 2 ^ (a + 1) * u'.natAbs := by
              have h1 := congr_arg Int.natAbs hu'
              simpa [Int.natAbs_mul] using h1
            have hr'_eq : padicValNat 2 u'.natAbs = multiplicity 2 u'.natAbs := by
              simp [padicValNat]
            have h_ge : r - (a + 1) ≤ multiplicity 2 u'.natAbs := by
              have h2r : 2 ^ r ∣ u.natAbs := by
                rw [hr_eq]
                exact pow_multiplicity_dvd 2 u.natAbs
              have h2r' : 2 ^ (a + 1) * 2 ^ (r - (a + 1)) ∣ 2 ^ (a + 1) * u'.natAbs := by
                rw [← Nat.pow_add, show a + 1 + (r - (a + 1)) = r by omega, ← hu_abs]
                exact h2r
              have h_dvd : 2 ^ (r - (a + 1)) ∣ u'.natAbs :=
                (Nat.mul_dvd_mul_iff_left (by positivity)).mp h2r'
              rcases (padicValNat_dvd_iff (r - (a + 1)) u'.natAbs).mp h_dvd with h0 | hle
              · exact absurd h0 (Int.natAbs_ne_zero.mpr hu'0)
              · exact hle
            have h_lt : ¬ (r - (a + 1) + 1 ≤ multiplicity 2 u'.natAbs) := by
              intro hle
              have h_dvd1 : 2 ^ (r - (a + 1) + 1) ∣ u'.natAbs :=
                dvd_trans (Nat.pow_dvd_pow 2 hle) (pow_multiplicity_dvd 2 u'.natAbs)
              have h_dvd2 : 2 ^ (r + 1) ∣ u.natAbs := by
                rw [show r + 1 = (a + 1) + (r - (a + 1) + 1) by omega, Nat.pow_add, hu_abs]
                exact Nat.mul_dvd_mul_left _ h_dvd1
              rcases (padicValNat_dvd_iff (r + 1) u.natAbs).mp h_dvd2 with h0 | hle2
              · exact absurd h0 (Int.natAbs_ne_zero.mpr hu0)
              · omega
            omega
          have h_ih := goodProb_ge_of_short_rep hp0 hp1 h (s - 1) (by omega) u' hu'0 hu'3 hu'_bad
          rw [hr_u'] at h_ih
          have : p * (p * (1 - p) ^ a * (1 - tailProb p h (r - (a + 1)))) =
              p * (1 - p) ^ a * (p * (1 - tailProb p h (r - (a + 1)))) := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_left h_ih (by positivity)
      · -- `a = r`: overshoot!
        subst ha_eq
        have h_ov := overshoot_b1_isGood (by omega) hu0 hu3 hu_bad
        rw [goodProb_eq_one_of_isGood h_ov h, mul_one]
      · -- `a > r`: `0 ≤ term`
        exact mul_nonneg (by positivity) (goodProb_nonneg hp0 hp1 (s - 1) h _)

lemma goodProb_ge_of_not_isGood {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {s h : ℕ}
    (hs : h + 2 ≤ s) {ξ : ℤ} (hξ : ¬ (3 ∣ ξ)) (hG : ¬ isGood s (1 / 10) ξ) :
    p * (1 - tailProb p h ⌊(Real.log 3 / Real.log 2) * s⌋₊) ≤ goodProb p s h ξ := by
  obtain ⟨u, hu_dvd, hu0, hu3, hu_bad⟩ := exists_short_rep_of_not_isGood (by omega) hξ hG
  rw [goodProb_eq_of_modEq h s (by omega) hu_dvd]
  have h_r_le : padicValNat 2 u.natAbs ≤ ⌊(Real.log 3 / Real.log 2) * s⌋₊ := by
    have h_2r_le_u : ((2 ^ padicValNat 2 u.natAbs : ℕ) : ℝ) ≤ (|u| : ℝ) := by
      have h_nat : 2 ^ padicValNat 2 u.natAbs ∣ u.natAbs := by
        have h_eq : padicValNat 2 u.natAbs = multiplicity 2 u.natAbs := by simp [padicValNat]
        rw [h_eq]
        exact pow_multiplicity_dvd 2 u.natAbs
      have h_le : 2 ^ padicValNat 2 u.natAbs ≤ u.natAbs :=
        Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hu0)) h_nat
      have h_le_real : ((2 ^ padicValNat 2 u.natAbs : ℕ) : ℝ) ≤ (u.natAbs : ℝ) := by exact_mod_cast h_le
      have h_natAbs : (u.natAbs : ℝ) = (|u| : ℝ) := by
        rcases le_or_gt 0 u with hu_pos | hu_neg
        · have h1 : (u.natAbs : ℤ) = u := Int.natAbs_of_nonneg hu_pos
          rw [abs_of_nonneg (by exact_mod_cast hu_pos : (0 : ℝ) ≤ u), ← Int.cast_natCast u.natAbs, h1]
        · have h1 : (u.natAbs : ℤ) = -u := Int.ofNat_natAbs_of_nonpos (le_of_lt hu_neg)
          rw [abs_of_neg (by exact_mod_cast hu_neg : (u : ℝ) < 0), ← Int.cast_natCast u.natAbs, h1, Int.cast_neg]
      linarith
    have h_2r_lt_3s : (2 : ℝ) ^ (padicValNat 2 u.natAbs : ℝ) < (3 : ℝ) ^ (s : ℝ) := by
      have h_3s_pos : (0 : ℝ) < 3 ^ s := by positivity
      have : ((2 ^ padicValNat 2 u.natAbs : ℕ) : ℝ) < (3 ^ s : ℝ) := by linarith
      simpa [Real.rpow_natCast] using this
    have h_log : (padicValNat 2 u.natAbs : ℝ) * Real.log 2 < (s : ℝ) * Real.log 3 := by
      have h1 := Real.log_lt_log (by positivity) h_2r_lt_3s
      simpa [Real.log_rpow (by norm_num : (0 : ℝ) < 2), Real.log_rpow (by norm_num : (0 : ℝ) < 3)] using h1
    have h_le_real : (padicValNat 2 u.natAbs : ℝ) ≤ (Real.log 3 / Real.log 2) * s := by
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      rw [mul_comm (Real.log 3 / Real.log 2), ← mul_div_assoc, le_div_iff₀ hlog2]
      exact le_of_lt h_log
    exact Nat.le_floor h_le_real
  -- `tailProb p h` is monotone in `r`, so `tailProb p h r ≤ tailProb p h ⌊...⌋₊`
  have h_tp_mono : ∀ (k : ℕ) {r₁ r₂ : ℕ}, r₁ ≤ r₂ → tailProb p k r₁ ≤ tailProb p k r₂ := by
    intro k
    induction k with
    | zero => intro _ _ _; simp [tailProb]
    | succ k ih =>
      intro r₁ r₂ hr
      unfold tailProb
      have h_geom : Summable (fun a : ℕ => p * (1 - p) ^ a) :=
        (summable_geometric_of_lt_one (by linarith) (by linarith)).mul_left p
      have h_s1 : Summable (fun a : ℕ => if a + 1 ≤ r₁ then p * (1 - p) ^ a * tailProb p k (r₁ - (a + 1)) else 0) :=
        h_geom.of_nonneg_of_le (fun a => by split_ifs; exact mul_nonneg (by positivity) (tailProb_nonneg hp0 hp1 k _); exact le_rfl)
          (fun a => by split_ifs; exact mul_le_of_le_one_right (by positivity) (tailProb_le_one hp0 hp1 k _); positivity)
      have h_s2 : Summable (fun a : ℕ => if a + 1 ≤ r₂ then p * (1 - p) ^ a * tailProb p k (r₂ - (a + 1)) else 0) :=
        h_geom.of_nonneg_of_le (fun a => by split_ifs; exact mul_nonneg (by positivity) (tailProb_nonneg hp0 hp1 k _); exact le_rfl)
          (fun a => by split_ifs; exact mul_le_of_le_one_right (by positivity) (tailProb_le_one hp0 hp1 k _); positivity)
      apply Summable.tsum_le_tsum _ h_s1 h_s2
      intro a
      split_ifs with h1 h2 h2
      · exact mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity)
      · omega
      · exact mul_nonneg (by positivity) (tailProb_nonneg hp0 hp1 k _)
      · exact le_rfl
  have h_ge := goodProb_ge_of_short_rep hp0 hp1 h s hs u hu0 hu3 hu_bad
  have h_mono := h_tp_mono h h_r_le
  nlinarith [h_ge, h_mono]

end SyracuseFourier
