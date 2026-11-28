import SyracuseFourier.Induction

/-!
# Main Theorem: Uniform Pointwise Fourier Decay for Supercritical Tilted 3-Adic Syracuse Measures

Proves Theorem 1 of the paper:
For every fixed `α > log₂ 3` (where `p = 1 / α ∈ (0, 1)`), there is `γ > 0` such that
for all `d ≥ 1` and all primitive frequencies `ξ : ℤ` with `3 ∤ ξ`,
`‖φ_d(ξ)‖ ≤ 2 * d ^ (-γ)`.
-/

noncomputable section

open Complex Real

namespace SyracuseFourier

/-- **Theorem 1** (`thm:main`): Uniform pointwise Fourier decay for supercritical tilted
3-adic Syracuse measures. -/
theorem main_theorem {α : ℝ} (hα : Real.log 3 / Real.log 2 < α) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ (d : ℕ), 1 ≤ d → ∀ (ξ : ℤ), ¬ (3 ∣ ξ) →
      ‖phi (1 / α) d ξ‖ ≤ 2 * (d : ℝ) ^ (-γ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hL_gt_one : 1 < Real.log 3 / Real.log 2 := by
    rw [one_lt_div hlog2]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hα_gt_one : 1 < α := lt_trans hL_gt_one hα
  have hp0 : 0 < 1 / α := one_div_pos.mpr (by linarith)
  have hp1 : 1 / α < 1 := (div_lt_one (by linarith)).mpr hα_gt_one
  have h_super : Real.log 3 / Real.log 2 < 1 / (1 / α) := by
    simpa [one_div_one_div] using hα
  obtain ⟨γ, hγ0, hM⟩ := induction_bound hp0 hp1 h_super
  refine ⟨γ, hγ0, fun d hd ξ hξ => ?_⟩
  have h_le_M : ‖phi (1 / α) d ξ‖ ≤ M (1 / α) d := by
    unfold M
    apply le_csSup
    · refine ⟨1, ?_⟩
      rintro r ⟨η, -, rfl⟩
      exact norm_phi_le_one hp0 hp1 d η
    · exact ⟨ξ, hξ, rfl⟩
  exact le_trans h_le_M (hM d hd)

end SyracuseFourier
