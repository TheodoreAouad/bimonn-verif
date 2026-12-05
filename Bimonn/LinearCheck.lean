/-
Copyright (c) 2026 Théodore Aouad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Théodore Aouad
-/
module

public import Bimonn.Bounds

/-!
# The linear check

Section 5.2.1 of the manuscript, Proposition 5.1 (Linear Check): if `(W, b)` are activated for
`(α, S, ⋄)`, the structuring element `S` is recovered by thresholding the weights, so
activation can be checked in linear time instead of trying every subset of the support.

## Main results

* `linear_check_dil_strict`, `linear_check_dil_large`: dilation, `S = (W > τ⊕)` for the strict
  activation inequality `L⊕ ≤ b < U⊕`, and `S = (W ≥ τ⊕)` for the large one `L⊕ < b ≤ U⊕`.
* `linear_check_ero_strict`, `linear_check_ero_large`: erosion, `S = (W ≥ τ⊖)` for
  `L⊖ ≤ b < U⊖`, and `S = (W > τ⊖)` for `L⊖ < b ≤ U⊖`.

## Difference with the manuscript

The manuscript writes `S = (W > τ⋄)` for both operations. For the erosion with the strict
activation inequality the threshold is large: at the bound `b = L⊖` the strict threshold misses
the smallest weight of `S` (`Bimonn.linear_check_ero_printed_fails`).

## Numbering

Statement numbers are those of the defended manuscript (final PDF, July 2024). The corrected
source of the manuscript (December 2026) inserts one proposition and four remarks in chapter 4:
see the section "Numbering" of the README for the correspondence.
-/

@[expose] public section

noncomputable section

open Finset

namespace Bimonn

variable {G : Type*}

/-- Threshold of the linear check for the dilation: `τ⊕ = (b - ∑ [W]₋) / (1/2 + α)`. -/
def tauDil (W : G → ℝ) (Ω : Finset G) (b α : ℝ) : ℝ :=
  (b - ∑ k ∈ Ω, min (W k) 0) / (1 / 2 + α)

/-- Threshold of the linear check for the erosion: `τ⊖ = (∑ [W]₊ - b) / (1/2 + α)`. -/
def tauEro (W : G → ℝ) (Ω : Finset G) (b α : ℝ) : ℝ :=
  (∑ k ∈ Ω, max (W k) 0 - b) / (1 / 2 + α)

/-- The erosion threshold at `b` is the dilation threshold at the dual bias `∑ W - b`. -/
theorem tauEro_eq_tauDil (W : G → ℝ) (Ω : Finset G) (b α : ℝ) :
    tauEro W Ω b α = tauDil W Ω (∑ k ∈ Ω, W k - b) α := by
  rw [tauEro, tauDil, sum_eq_sum_max_add_sum_min W Ω]
  ring_nf

variable [DecidableEq G]

/-- Proposition 5.1, dilation, strict activation inequality: `S = (W > τ⊕)`. -/
theorem linear_check_dil_strict {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1 / 2) {W : G → ℝ}
    {Ω S : Finset G} (hS : S.Nonempty) {b : ℝ}
    (hL : lower Op.dil W Ω S hS α ≤ b) (hU : b < upper Op.dil W Ω S hS α) {k : G} (hk : k ∈ Ω) :
    k ∈ S ↔ tauDil W Ω b α < W k := by
  have hc : 0 < 1 / 2 + α := by linarith
  have hN := sum_min_zero_nonpos W Ω
  simp only [lower, upper, lowerDil, upperDil] at hL hU
  have h1 : 0 ≤ ∑ s ∈ S, max (W s) 0 := Finset.sum_nonneg fun _ _ => le_max_right _ _
  have h3 : 0 ≤ (1 / 2 - α) * ∑ s ∈ S, max (W s) 0 := mul_nonneg (by linarith) h1
  constructor
  · intro hkS
    rw [tauDil, div_lt_iff₀ hc]
    have := Finset.inf'_le W hkS
    nlinarith
  · intro h
    by_contra hkS
    rw [tauDil, div_lt_iff₀ hc] at h
    have hkΩS : k ∈ Ω \ S := Finset.mem_sdiff.mpr ⟨hk, hkS⟩
    have h2 : max (W k) 0 ≤ ∑ j ∈ Ω \ S, max (W j) 0 :=
      Finset.single_le_sum (f := fun j => max (W j) 0) (fun _ _ => le_max_right _ _) hkΩS
    have hWk := le_max_left (W k) 0
    have h4 : 0 ≤ ∑ j ∈ Ω \ S, max (W j) 0 := Finset.sum_nonneg fun _ _ => le_max_right _ _
    have hpos : 0 < W k := by nlinarith
    have : max (W k) 0 = W k := max_eq_left hpos.le
    nlinarith

/-- Proposition 5.1, dilation, large activation inequality: `S = (W ≥ τ⊕)`. -/
theorem linear_check_dil_large {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1 / 2) {W : G → ℝ}
    {Ω S : Finset G} (hS : S.Nonempty) {b : ℝ}
    (hL : lower Op.dil W Ω S hS α < b) (hU : b ≤ upper Op.dil W Ω S hS α) {k : G} (hk : k ∈ Ω) :
    k ∈ S ↔ tauDil W Ω b α ≤ W k := by
  have hc : 0 < 1 / 2 + α := by linarith
  have hN := sum_min_zero_nonpos W Ω
  simp only [lower, upper, lowerDil, upperDil] at hL hU
  have h1 : 0 ≤ ∑ s ∈ S, max (W s) 0 := Finset.sum_nonneg fun _ _ => le_max_right _ _
  have h3 : 0 ≤ (1 / 2 - α) * ∑ s ∈ S, max (W s) 0 := mul_nonneg (by linarith) h1
  constructor
  · intro hkS
    rw [tauDil, div_le_iff₀ hc]
    have := Finset.inf'_le W hkS
    nlinarith
  · intro h
    by_contra hkS
    rw [tauDil, div_le_iff₀ hc] at h
    have hkΩS : k ∈ Ω \ S := Finset.mem_sdiff.mpr ⟨hk, hkS⟩
    have h2 : max (W k) 0 ≤ ∑ j ∈ Ω \ S, max (W j) 0 :=
      Finset.single_le_sum (f := fun j => max (W j) 0) (fun _ _ => le_max_right _ _) hkΩS
    have hWk := le_max_left (W k) 0
    have h4 : 0 ≤ ∑ j ∈ Ω \ S, max (W j) 0 := Finset.sum_nonneg fun _ _ => le_max_right _ _
    have hpos : 0 < W k := by nlinarith
    have : max (W k) 0 = W k := max_eq_left hpos.le
    nlinarith

/-- Proposition 5.1, erosion, strict activation inequality: `S = (W ≥ τ⊖)`, a large
threshold. -/
theorem linear_check_ero_strict {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1 / 2) {W : G → ℝ}
    {Ω S : Finset G} (hS : S.Nonempty) {b : ℝ}
    (hL : lower Op.ero W Ω S hS α ≤ b) (hU : b < upper Op.ero W Ω S hS α) {k : G} (hk : k ∈ Ω) :
    k ∈ S ↔ tauEro W Ω b α ≤ W k := by
  rw [tauEro_eq_tauDil]
  apply linear_check_dil_large hα hα' hS _ _ hk
  · simp only [lower, upper, upperEro] at hU ⊢
    linarith
  · simp only [lower, upper, lowerEro] at hL ⊢
    linarith

/-- Proposition 5.1, erosion, large activation inequality: `S = (W > τ⊖)`. -/
theorem linear_check_ero_large {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1 / 2) {W : G → ℝ}
    {Ω S : Finset G} (hS : S.Nonempty) {b : ℝ}
    (hL : lower Op.ero W Ω S hS α < b) (hU : b ≤ upper Op.ero W Ω S hS α) {k : G} (hk : k ∈ Ω) :
    k ∈ S ↔ tauEro W Ω b α < W k := by
  rw [tauEro_eq_tauDil]
  apply linear_check_dil_strict hα hα' hS _ _ hk
  · simp only [lower, upper, upperEro] at hU ⊢
    linarith
  · simp only [lower, upper, lowerEro] at hL ⊢
    linarith

end Bimonn
