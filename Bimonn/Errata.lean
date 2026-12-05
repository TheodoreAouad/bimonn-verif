/-
Copyright (c) 2026 Théodore Aouad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Théodore Aouad
-/
module

public import Bimonn.Activation
public import Bimonn.LinearCheck

/-!
# Errata of the manuscript, with machine-checked counterexamples

Several details around Theorem 4.1 do not hold as printed. They are checked here on
the smallest example: the grid `ℤ`, the weight support `Ω = {0}`, the structuring element
`S = {0}` and the weight `W = 1`.

* `upperEro_printed_closed_form_wrong`: the closed form printed for `U⊖` in equation (4.31),
  `∑ s ∈ S, W s + (1/2 + α) * ∑ k ∈ Ω, [W k]₋`, is not `∑ k ∈ Ω, W k - L⊕` when `α < 1/2`.
  The correct closed form is `Bimonn.upperEro_eq`.
* `activation_not_antitone`: Proposition 4.3 is stated in the wrong direction. Activation for
  `α₂` does not give activation for a smaller `α₁`; the true direction is
  `Bimonn.activated_of_le`.
* `strict_dual_threshold_depends_on_representative`: Corollary 4.1 writes the dual thresholded
  convolution with a strict threshold, `I ⋆ W > ∑ W - b`. At the boundary `b = L⊕` it then
  depends on the almost binary representative; the dual threshold is large
  (`Bimonn.thresholded_conv_dual`, `Bimonn.forall_dilation_iff_forall_erosion`).
* Proposition 4.8 holds with a strict inequality (`Bimonn.exists_activated_iff`), and the set
  (4.37) written with two large inequalities always contains the zero weights
  (`Bimonn.zero_weights_closed_bounds`).
* `zero_bias_activated`: the bias `0` can be activated when `α = 1/2`, so "`b > 0`" has to be
  read "`b ≥ 0`" (`Bimonn.bias_nonneg_of_activated`); it is strict for `α < 1/2`
  (`Bimonn.bias_pos_of_activated`).
* `activated_full_dilation_bias_lt_min`: Proposition 4.12 claims that an activated bias is at
  least the smallest weight; this fails for a dilation by the whole support.
* `linear_check_ero_printed_fails`: Proposition 5.1 writes the strict threshold `W > τ⋄` for the
  erosion too; with the strict activation inequality it is large, `W ≥ τ⊖`
  (`Bimonn.linear_check_ero_strict`).

## Numbering

Statement numbers are those of the defended manuscript (final PDF, July 2024). The corrected
source of the manuscript (December 2026) inserts one proposition and four remarks in chapter 4:
see the section "Numbering" of the README for the correspondence.
-/

@[expose] public section

noncomputable section

open Finset

namespace Bimonn

/-- The closed form printed for `U⊖` in equation (4.31) of the manuscript. -/
def upperEroPrinted {G : Type*} (W : G → ℝ) (Ω S : Finset G) (α : ℝ) : ℝ :=
  ∑ s ∈ S, W s + (1 / 2 + α) * ∑ k ∈ Ω, min (W k) 0

/-- With `Ω = S = {0}`, `W = 1` and `α = 1/4`, the bias `b = 9/10` satisfies the erosion
inequalities written with the printed closed form of `U⊖`, but the thresholded convolution is
not the erosion on every almost binary image. -/
theorem upperEro_printed_closed_form_wrong :
    lowerEro (fun _ : ℤ => (1 : ℝ)) {0} {0} (Finset.singleton_nonempty 0) (1 / 4) ≤ 9 / 10 ∧
      9 / 10 < upperEroPrinted (fun _ : ℤ => (1 : ℝ)) {0} {0} (1 / 4) ∧
      ¬ ∀ I : ℤ → ℝ, AlmostBinary (1 / 4) I →
        erosion (binarize I) {0} = {x | 9 / 10 < conv I (fun _ => 1) {0} x} := by
  have hmin : min (1 : ℝ) 0 = 0 := min_eq_right zero_le_one
  refine ⟨?_, ?_, ?_⟩
  · norm_num [lowerEro, upperDil, hmin]
  · norm_num [upperEroPrinted, hmin]
  · rw [erosion_equiv_strict (by norm_num) (by norm_num) (fun _ : ℤ => (1 : ℝ))
      (Finset.Subset.refl _) (Finset.singleton_nonempty 0) (9 / 10)]
    norm_num [upperEro, lowerDil]

/-- With `Ω = S = {0}`, `W = 1` and `α = 1/2`, the bias `0` is activated for the dilation. -/
theorem zero_bias_activated :
    lower Op.dil (fun _ : ℤ => (1 : ℝ)) {0} {0} (Finset.singleton_nonempty 0) (1 / 2) ≤ 0 ∧
      0 < upper Op.dil (fun _ : ℤ => (1 : ℝ)) {0} {0} (Finset.singleton_nonempty 0) (1 / 2) := by
  have hmin : min (1 : ℝ) 0 = 0 := min_eq_right zero_le_one
  constructor
  · norm_num [lower, lowerDil]
  · norm_num [upper, upperDil, hmin]

/-- Proposition 4.3 as printed fails: with `Ω = S = {0}` and `W = 1`, the bias `9/10` is
activated for the dilation with `α = 1/2` but not with the smaller parameter `α = 1/4`. -/
theorem activation_not_antitone :
    (lower Op.dil (fun _ : ℤ => (1 : ℝ)) {0} {0} (Finset.singleton_nonempty 0) (1 / 2) ≤ 9 / 10 ∧
      9 / 10 <
        upper Op.dil (fun _ : ℤ => (1 : ℝ)) {0} {0} (Finset.singleton_nonempty 0) (1 / 2)) ∧
    ¬ (lower Op.dil (fun _ : ℤ => (1 : ℝ)) {0} {0} (Finset.singleton_nonempty 0) (1 / 4) ≤ 9 / 10 ∧
      9 / 10 <
        upper Op.dil (fun _ : ℤ => (1 : ℝ)) {0} {0} (Finset.singleton_nonempty 0) (1 / 4)) := by
  have hmin : min (1 : ℝ) 0 = 0 := min_eq_right zero_le_one
  constructor
  · constructor
    · norm_num [lower, lowerDil]
    · norm_num [upper, upperDil, hmin]
  · rintro ⟨_, h⟩
    norm_num [upper, upperDil, hmin] at h

/-- Corollary 4.1 at the boundary: with `Ω = S = {0}`, `W = 1` and `α = 1/4`, the bias `1/4`
is activated for the dilation and `∑ W - b = 3/4`. The constant images `3/4` and `4/5` have the
same binary image, but the strict threshold `I ⋆ W > 3/4` separates them. -/
theorem strict_dual_threshold_depends_on_representative :
    (lower Op.dil (fun _ : ℤ => (1 : ℝ)) {0} {0} (Finset.singleton_nonempty 0) (1 / 4) ≤ 1 / 4 ∧
      1 / 4 <
        upper Op.dil (fun _ : ℤ => (1 : ℝ)) {0} {0} (Finset.singleton_nonempty 0) (1 / 4)) ∧
    ∃ I₁ I₂ : ℤ → ℝ, AlmostBinary (1 / 4) I₁ ∧ AlmostBinary (1 / 4) I₂ ∧
      binarize I₁ = binarize I₂ ∧
      ({x | (3 / 4 : ℝ) < conv I₁ (fun _ => 1) {0} x} : Set ℤ) ≠
        {x | (3 / 4 : ℝ) < conv I₂ (fun _ => 1) {0} x} := by
  have hmin : min (1 : ℝ) 0 = 0 := min_eq_right zero_le_one
  refine ⟨⟨by norm_num [lower, lowerDil], by norm_num [upper, upperDil, hmin]⟩,
    fun _ => 3 / 4, fun _ => 4 / 5, ?_, ?_, ?_, ?_⟩
  · exact fun _ => Or.inr ⟨by norm_num, by norm_num⟩
  · exact fun _ => Or.inr ⟨by norm_num, by norm_num⟩
  · ext x
    exact iff_of_true (by rw [mem_binarize]; norm_num) (by rw [mem_binarize]; norm_num)
  · intro h
    have h2 : (0 : ℤ) ∈ ({x | (3 / 4 : ℝ) < conv (fun _ => 4 / 5) (fun _ => 1) {0} x} : Set ℤ) := by
      change (3 / 4 : ℝ) < conv (fun _ => 4 / 5) (fun _ => 1) {0} (0 : ℤ)
      norm_num [conv]
    rw [← h] at h2
    have h1 : (3 / 4 : ℝ) < conv (fun _ => 3 / 4) (fun _ => 1) {0} (0 : ℤ) := h2
    norm_num [conv] at h1

/-- Proposition 4.12 as printed fails: with `Ω = S = {0, 1}`, `W = 1` and `α = 1/2`, the bias
`1/2` is activated for the dilation, yet it is below the smallest weight. -/
theorem activated_full_dilation_bias_lt_min :
    lower Op.dil (fun _ : ℤ => (1 : ℝ)) {0, 1} {0, 1} ⟨0, by simp⟩ (1 / 2) ≤ 1 / 2 ∧
      1 / 2 < upper Op.dil (fun _ : ℤ => (1 : ℝ)) {0, 1} {0, 1} ⟨0, by simp⟩ (1 / 2) ∧
      (1 / 2 : ℝ) < ({0, 1} : Finset ℤ).inf' ⟨0, by simp⟩ fun _ => (1 : ℝ) := by
  have hmin : min (1 : ℝ) 0 = 0 := min_eq_right zero_le_one
  refine ⟨?_, ?_, ?_⟩
  · norm_num [lower, lowerDil]
  · norm_num [upper, upperDil, hmin]
  · simp
    norm_num

/-- Proposition 5.1 as printed fails for the erosion: with `Ω = S = {0}`, `W = 1`, `α = 1/2`
and `b = 0`, the pair is activated for the erosion (`L⊖ = 0 ≤ b < 1 = U⊖`), but the strict
threshold `W > τ⊖ = 1` selects no weight. -/
theorem linear_check_ero_printed_fails :
    (lower Op.ero (fun _ : ℤ => (1 : ℝ)) {0} {0} (Finset.singleton_nonempty 0) (1 / 2) ≤ 0 ∧
      (0 : ℝ) < upper Op.ero (fun _ : ℤ => (1 : ℝ)) {0} {0} (Finset.singleton_nonempty 0) (1 / 2)) ∧
    ¬ (tauEro (fun _ : ℤ => (1 : ℝ)) {0} 0 (1 / 2) < 1) := by
  have hmin : min (1 : ℝ) 0 = 0 := min_eq_right zero_le_one
  have hmax : max (1 : ℝ) 0 = 1 := max_eq_left zero_le_one
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · norm_num [lower, lowerEro, upperDil, hmin]
  · norm_num [upper, upperEro, lowerDil, hmax]
  · norm_num [tauEro, hmax]

end Bimonn
