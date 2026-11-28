import Mathlib

/-!
# Core Definitions for Uniform Pointwise Fourier Decay of Tilted 3-Adic Syracuse Measures

This file defines:
- `e t`: the complex exponential `exp (2 * π * I * t)`
- `circleDist t`: distance to the nearest integer `‖t‖_{ℝ/ℤ}`
- `inv2Mod k a`: modular inverse of `2^a` modulo `3^k`
- `phi p d η`: depth-`d` Fourier coefficient `φ_d(η)` of the tilted Syracuse law with parameter `p ∈ (0, 1)`
- `M p d`: maximum of `‖φ_d(η)‖` over primitive frequencies `3 ∤ η`
- `isGood d ε η` and `isBad d ε η`: the good and bad frequency sets `G̃_d(ε)` and `B̃_d(ε)`
-/

noncomputable section

open Complex Real

namespace SyracuseFourier

/-- Complex exponential `e(t) = exp(2πit)`. -/
def e (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))

lemma norm_e (t : ℝ) : ‖e t‖ = 1 := by
  unfold e
  rw [show (2 * Real.pi * Complex.I * (t : ℂ)) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma e_add (s t : ℝ) : e (s + t) = e s * e t := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma e_int (k : ℤ) : e (k : ℝ) = 1 := by
  unfold e
  rw [show (2 * Real.pi * Complex.I * ((k : ℝ) : ℂ)) = (k : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I k

lemma e_eq_of_sub_int {s t : ℝ} (h : ∃ k : ℤ, s - t = k) : e s = e t := by
  rcases h with ⟨k, hk⟩
  have hs : s = t + k := by linarith
  rw [hs, e_add, e_int, mul_one]

/-- Distance to the nearest integer `‖t‖_{ℝ/ℤ}`. -/
def circleDist (t : ℝ) : ℝ :=
  |t - round t|

lemma circleDist_nonneg (t : ℝ) : 0 ≤ circleDist t :=
  abs_nonneg _

lemma circleDist_le_half (t : ℝ) : circleDist t ≤ 1 / 2 :=
  abs_sub_round t

lemma circleDist_le_abs_sub_int (t : ℝ) (k : ℤ) : circleDist t ≤ |t - k| := by
  unfold circleDist
  by_cases hk : k = round t
  · subst hk; exact le_rfl
  · have h1 : |t - round t| ≤ 1 / 2 := abs_sub_round t
    have h2 : (1 : ℝ) ≤ |((round t - k : ℤ) : ℝ)| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr (Ne.symm hk))
    have h3 : (1 : ℝ) ≤ |t - round t| + |t - k| := by
      calc (1 : ℝ) ≤ |((round t - k : ℤ) : ℝ)| := h2
        _ = |(t - k) - (t - round t)| := by push_cast; ring_nf
        _ ≤ |t - k| + |t - round t| := abs_sub _ _
        _ = |t - round t| + |t - k| := add_comm _ _
    linarith

lemma circleDist_two_mul_le (t : ℝ) : circleDist (2 * t) ≤ 2 * circleDist t := by
  have h : circleDist (2 * t) ≤ |2 * t - ((2 * round t : ℤ) : ℝ)| :=
    circleDist_le_abs_sub_int (2 * t) (2 * round t)
  calc
    circleDist (2 * t) ≤ |2 * t - ((2 * round t : ℤ) : ℝ)| := h
    _ = |2 * (t - round t)| := by push_cast; ring_nf
    _ = 2 * |t - round t| := by rw [abs_mul, abs_of_pos (by norm_num)]
    _ = 2 * circleDist t := rfl

/-- Modular inverse of `2^a` modulo `3^k` as an integer in `[0, 3^k)`. -/
def inv2Mod (k a : ℕ) : ℤ :=
  ((2 ^ a : ZMod (3 ^ k))⁻¹).val

/-- Depth-`d` Fourier coefficient `φ_d(η)` of the tilted Syracuse law with parameter `p`. -/
def phi (p : ℝ) : ℕ → ℤ → ℂ
  | 0, _ => 1
  | d + 1, η =>
    ∑' a : ℕ, ((p * (1 - p) ^ a : ℝ) : ℂ) *
      e (((inv2Mod (d + 1) (a + 1) * η : ℤ) : ℝ) / (3 ^ (d + 1) : ℝ)) *
      phi p d (inv2Mod (d + 1) (a + 1) * η)

/-- Maximum of `‖φ_d(η)‖` over primitive frequencies `3 ∤ η` (for `d ≥ 1`). -/
def M (p : ℝ) (d : ℕ) : ℝ :=
  sSup { r : ℝ | ∃ η : ℤ, ¬ (3 ∣ η) ∧ r = ‖phi p d η‖ }

/-- Good frequency set `G̃_d(ε)`: `3 ∤ η` and `‖2⁻¹ η / 3^d‖_{ℝ/ℤ} ≥ ε`. -/
def isGood (d : ℕ) (ε : ℝ) (η : ℤ) : Prop :=
  ¬ (3 ∣ η) ∧ ε ≤ circleDist (((inv2Mod d 1 * η : ℤ) : ℝ) / (3 ^ d : ℝ))

/-- Bad frequency set `B̃_d(ε)`: `3 ∤ η` and `‖η / 3^d‖_{ℝ/ℤ} < 2ε`. -/
def isBad (d : ℕ) (ε : ℝ) (η : ℤ) : Prop :=
  ¬ (3 ∣ η) ∧ circleDist ((η : ℝ) / (3 ^ d : ℝ)) < 2 * ε

end SyracuseFourier
