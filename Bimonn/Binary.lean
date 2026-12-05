/-
Copyright (c) 2026 Théodore Aouad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Théodore Aouad
-/
module

public import Bimonn.Equivalence

/-!
# Binary images: Propositions 2.4, 4.1 and 4.2

The statements of the manuscript on binary images are Theorem 4.1 read at `α = 1/2`: an almost
binary image of parameter `1/2` is exactly the indicator `𝟙_X` of a binary image `X`.

## Main results

* `dilation_eq_conv_indicator`, `erosion_eq_conv_indicator`: Proposition 2.4,
  `X ⊕ S = (𝟙_X ⋆ 𝟙_S ≥ 1)` and `X ⊖ S = (𝟙_X ⋆ 𝟙_S ≥ |S|)`.
* `binary_dilation_equiv`, `binary_erosion_equiv`: Proposition 4.2 (real weights).
* `binary_dilation_equiv_of_nonneg`, `binary_erosion_equiv_of_nonneg`: Proposition 4.1
  (nonnegative weights).

## Numbering

Statement numbers are those of the defended manuscript (final PDF, July 2024). The corrected
source of the manuscript (December 2026) inserts one proposition and four remarks in chapter 4:
see the section "Numbering" of the README for the correspondence.
-/

@[expose] public section

noncomputable section

open Finset

namespace Bimonn

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

omit [AddCommGroup G] [DecidableEq G] in
/-- A statement on all binary images is a statement on all almost binary images of
parameter `1/2`. -/
theorem forall_binary_iff_forall_almostBinary (F : Set G → (G → ℝ) → Prop) :
    (∀ X : Set G, F X (indicator X)) ↔
      ∀ I : G → ℝ, AlmostBinary (1 / 2) I → F (binarize I) I := by
  constructor
  · intro H I hI
    have h := H (binarize I)
    rw [← hI.eq_indicator] at h
    exact h
  · intro H X
    have h := H (indicator X) (almostBinary_indicator X)
    rw [binarize_indicator] at h
    exact h

/-! ## Proposition 4.2: real weights -/

/-- **Proposition 4.2, dilation.** For real weights,
`[∀ X, X ⊕ S = (𝟙_X ⋆ W > b)] ↔ ∑ k ∈ Ω \ S, [W k]₊ ≤ b < min_{s ∈ S} W s + ∑ k ∈ Ω, [W k]₋`. -/
theorem binary_dilation_equiv (W : G → ℝ) {Ω S : Finset G} (hSΩ : S ⊆ Ω) (hS : S.Nonempty)
    (b : ℝ) :
    (∀ X : Set G, dilation X S = {x | b < conv (indicator X) W Ω x}) ↔
      ∑ k ∈ Ω \ S, max (W k) 0 ≤ b ∧ b < S.inf' hS W + ∑ k ∈ Ω, min (W k) 0 := by
  have hL : lowerDil W Ω S (1 / 2) = ∑ k ∈ Ω \ S, max (W k) 0 := by
    rw [lowerDil]
    norm_num
  have hU : upperDil W Ω S hS (1 / 2) = S.inf' hS W + ∑ k ∈ Ω, min (W k) 0 := by
    rw [upperDil]
    norm_num
  rw [forall_binary_iff_forall_almostBinary fun X I => dilation X S = {x | b < conv I W Ω x},
    dilation_equiv_strict (by norm_num) le_rfl W hSΩ hS b, hL, hU]

omit [AddCommGroup G] in
/-- At `α = 1/2`, the erosion bounds are equivalent to the bounds printed in Proposition 4.2. -/
theorem ero_bounds_half_iff (W : G → ℝ) {Ω S : Finset G} (hSΩ : S ⊆ Ω) (hS : S.Nonempty)
    (b : ℝ) :
    (lowerEro W Ω S hS (1 / 2) ≤ b ∧ b < upperEro W Ω S (1 / 2)) ↔
      ∑ k ∈ Ω, max (W k) 0 - S.inf' hS W ≤ b ∧ b < ∑ s ∈ S, W s + ∑ k ∈ Ω, min (W k) 0 := by
  have hL : lowerEro W Ω S hS (1 / 2) = ∑ k ∈ Ω, max (W k) 0 - S.inf' hS W := by
    rw [lowerEro_eq]
    norm_num
  have hU : upperEro W Ω S (1 / 2) = ∑ s ∈ S, max (W s) 0 + ∑ k ∈ Ω, min (W k) 0 := by
    rw [upperEro_eq W hSΩ]
    norm_num
  have hle : ∑ s ∈ S, W s ≤ ∑ s ∈ S, max (W s) 0 :=
    Finset.sum_le_sum fun s _ => le_max_left _ _
  constructor
  · rintro ⟨h1, h2⟩
    have hpos : ∀ s ∈ S, 0 < W s :=
      weights_pos_of_activated Op.ero (by norm_num : (0 : ℝ) < 1 / 2) le_rfl hS h1 h2
    have hsum : ∑ s ∈ S, max (W s) 0 = ∑ s ∈ S, W s :=
      Finset.sum_congr rfl fun s hs => max_eq_left (hpos s hs).le
    rw [hL] at h1
    rw [hU] at h2
    exact ⟨h1, by linarith⟩
  · rintro ⟨h1, h2⟩
    rw [hL, hU]
    exact ⟨h1, by linarith⟩

omit [DecidableEq G] in
/-- **Proposition 4.2, erosion.** For real weights,
`[∀ X, X ⊖ S = (𝟙_X ⋆ W > b)] ↔
  ∑ k ∈ Ω, [W k]₊ - min_{s ∈ S} W s ≤ b < ∑ s ∈ S, W s + ∑ k ∈ Ω, [W k]₋`. -/
theorem binary_erosion_equiv (W : G → ℝ) {Ω S : Finset G} (hSΩ : S ⊆ Ω) (hS : S.Nonempty)
    (b : ℝ) :
    (∀ X : Set G, erosion X S = {x | b < conv (indicator X) W Ω x}) ↔
      ∑ k ∈ Ω, max (W k) 0 - S.inf' hS W ≤ b ∧ b < ∑ s ∈ S, W s + ∑ k ∈ Ω, min (W k) 0 := by
  classical
  rw [forall_binary_iff_forall_almostBinary fun X I => erosion X S = {x | b < conv I W Ω x},
    erosion_equiv_strict (by norm_num) le_rfl W hSΩ hS b, ero_bounds_half_iff W hSΩ hS b]

/-! ## Proposition 4.1: nonnegative weights -/

/-- **Proposition 4.1, dilation.** For nonnegative weights,
`[∀ X, X ⊕ S = (𝟙_X ⋆ W > b)] ↔ ∑ k ∈ Ω \ S, W k ≤ b < min_{s ∈ S} W s`. -/
theorem binary_dilation_equiv_of_nonneg {W : G → ℝ} {Ω S : Finset G} (hW : ∀ k ∈ Ω, 0 ≤ W k)
    (hSΩ : S ⊆ Ω) (hS : S.Nonempty) (b : ℝ) :
    (∀ X : Set G, dilation X S = {x | b < conv (indicator X) W Ω x}) ↔
      ∑ k ∈ Ω \ S, W k ≤ b ∧ b < S.inf' hS W := by
  have h1 : ∑ k ∈ Ω \ S, max (W k) 0 = ∑ k ∈ Ω \ S, W k :=
    Finset.sum_congr rfl fun k hk => max_eq_left (hW k (Finset.mem_sdiff.1 hk).1)
  have h2 : ∑ k ∈ Ω, min (W k) 0 = 0 :=
    Finset.sum_eq_zero fun k hk => min_eq_right (hW k hk)
  rw [binary_dilation_equiv W hSΩ hS b, h1, h2, add_zero]

omit [DecidableEq G] in
/-- **Proposition 4.1, erosion.** For nonnegative weights,
`[∀ X, X ⊖ S = (𝟙_X ⋆ W > b)] ↔ ∑ k ∈ Ω, W k - min_{s ∈ S} W s ≤ b < ∑ s ∈ S, W s`. -/
theorem binary_erosion_equiv_of_nonneg {W : G → ℝ} {Ω S : Finset G} (hW : ∀ k ∈ Ω, 0 ≤ W k)
    (hSΩ : S ⊆ Ω) (hS : S.Nonempty) (b : ℝ) :
    (∀ X : Set G, erosion X S = {x | b < conv (indicator X) W Ω x}) ↔
      ∑ k ∈ Ω, W k - S.inf' hS W ≤ b ∧ b < ∑ s ∈ S, W s := by
  classical
  have h1 : ∑ k ∈ Ω, max (W k) 0 = ∑ k ∈ Ω, W k :=
    Finset.sum_congr rfl fun k hk => max_eq_left (hW k hk)
  have h2 : ∑ k ∈ Ω, min (W k) 0 = 0 :=
    Finset.sum_eq_zero fun k hk => min_eq_right (hW k hk)
  rw [binary_erosion_equiv W hSΩ hS b, h1, h2, add_zero]

/-! ## Proposition 2.4: binary weights -/

omit [DecidableEq G] in
/-- **Proposition 2.4, dilation.** `X ⊕ S = (𝟙_X ⋆ 𝟙_S ≥ 1)`: the convolution counts the
elements `s` of `S` such that `x - s ∈ X`. -/
theorem dilation_eq_conv_indicator (X : Set G) {S : Finset G} (hS : S.Nonempty) :
    dilation X S = {x | 1 ≤ conv (indicator X) (fun _ => 1) S x} := by
  classical
  have hmin : min (1 : ℝ) 0 = 0 := min_eq_right zero_le_one
  have h := (dilation_equiv_large (α := 1 / 2) (by norm_num) le_rfl (fun _ : G => (1 : ℝ))
    (Finset.Subset.refl S) hS 1).2
      ⟨by norm_num [lowerDil], by norm_num [upperDil, Finset.inf'_const, hmin]⟩
  have h' := h (indicator X) (almostBinary_indicator X)
  rw [binarize_indicator] at h'
  exact h'

omit [DecidableEq G] in
/-- **Proposition 2.4, erosion.** `X ⊖ S = (𝟙_X ⋆ 𝟙_S ≥ |S|)`. -/
theorem erosion_eq_conv_indicator (X : Set G) {S : Finset G} (hS : S.Nonempty) :
    erosion X S = {x | (S.card : ℝ) ≤ conv (indicator X) (fun _ => 1) S x} := by
  classical
  have hmin : min (1 : ℝ) 0 = 0 := min_eq_right zero_le_one
  have h := (erosion_equiv_large (α := 1 / 2) (by norm_num) le_rfl (fun _ : G => (1 : ℝ))
    (Finset.Subset.refl S) hS (S.card : ℝ)).2
      ⟨by norm_num [lowerEro, upperDil, Finset.inf'_const, hmin],
        by norm_num [upperEro, lowerDil]⟩
  have h' := h (indicator X) (almostBinary_indicator X)
  rw [binarize_indicator] at h'
  exact h'

end Bimonn
