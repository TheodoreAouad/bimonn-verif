/-
Copyright (c) 2026 Théodore Aouad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Théodore Aouad
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# The activation bounds

The four bounds `L⊕`, `U⊕`, `L⊖`, `U⊖` of Theorem 4.1 of the manuscript, and what the
activation inequalities `L ≤ b < U` imply on the weights and on the bias. Nothing here uses
images: it is pure arithmetic on the weights `W : G → ℝ`, their finite support `Ω` and the
structuring element `S ⊆ Ω`.

Notation: `[w]₊ = max w 0` and `[w]₋ = min w 0` (the negative part is nonpositive, as in the
manuscript).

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

theorem sum_min_zero_nonpos (W : G → ℝ) (Ω : Finset G) : ∑ k ∈ Ω, min (W k) 0 ≤ 0 :=
  Finset.sum_nonpos fun _ _ => min_le_right _ _

/-- A sum splits into its positive part and its negative part. -/
theorem sum_eq_sum_max_add_sum_min (W : G → ℝ) (Ω : Finset G) :
    ∑ k ∈ Ω, W k = ∑ k ∈ Ω, max (W k) 0 + ∑ k ∈ Ω, min (W k) 0 := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by rw [max_add_min, add_zero]

/-! ## The four bounds -/

/-- Upper bound for the dilation:
`U⊕(W, S, α) = (1/2 + α) * min_{s ∈ S} W s + ∑ k ∈ Ω, [W k]₋`. -/
def upperDil (W : G → ℝ) (Ω S : Finset G) (hS : S.Nonempty) (α : ℝ) : ℝ :=
  (1 / 2 + α) * S.inf' hS W + ∑ k ∈ Ω, min (W k) 0

/-- Lower bound for the erosion: `L⊖ = ∑ k ∈ Ω, W k - U⊕`. -/
def lowerEro (W : G → ℝ) (Ω S : Finset G) (hS : S.Nonempty) (α : ℝ) : ℝ :=
  ∑ k ∈ Ω, W k - upperDil W Ω S hS α

/-- Closed form of the lower erosion bound (equation (4.32) of the manuscript). -/
theorem lowerEro_eq (W : G → ℝ) (Ω S : Finset G) (hS : S.Nonempty) (α : ℝ) :
    lowerEro W Ω S hS α = ∑ k ∈ Ω, max (W k) 0 - (1 / 2 + α) * S.inf' hS W := by
  rw [lowerEro, upperDil, sum_eq_sum_max_add_sum_min W Ω]
  ring

/-- If `U⊕` is positive, the weights are positive on the structuring element. -/
theorem weights_pos_of_upperDil_pos {α : ℝ} (hα : 0 < α) {W : G → ℝ} {Ω S : Finset G}
    (hS : S.Nonempty) (h : 0 < upperDil W Ω S hS α) : ∀ s ∈ S, 0 < W s := by
  intro s hs
  have hneg := sum_min_zero_nonpos W Ω
  have hmin : S.inf' hS W ≤ W s := Finset.inf'_le W hs
  by_contra hcon
  rw [not_lt] at hcon
  have : (1 / 2 + α) * S.inf' hS W ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (hmin.trans hcon)
  rw [upperDil] at h
  linarith

variable [DecidableEq G]

/-- Lower bound for the dilation:
`L⊕(W, S, α) = ∑ k ∈ Ω \ S, [W k]₊ + (1/2 - α) * ∑ s ∈ S, [W s]₊`. -/
def lowerDil (W : G → ℝ) (Ω S : Finset G) (α : ℝ) : ℝ :=
  ∑ k ∈ Ω \ S, max (W k) 0 + (1 / 2 - α) * ∑ s ∈ S, max (W s) 0

/-- Upper bound for the erosion: `U⊖ = ∑ k ∈ Ω, W k - L⊕`. -/
def upperEro (W : G → ℝ) (Ω S : Finset G) (α : ℝ) : ℝ :=
  ∑ k ∈ Ω, W k - lowerDil W Ω S α

theorem lowerDil_nonneg {α : ℝ} (hα : α ≤ 1 / 2) (W : G → ℝ) (Ω S : Finset G) :
    0 ≤ lowerDil W Ω S α := by
  have h1 : 0 ≤ ∑ k ∈ Ω \ S, max (W k) 0 := Finset.sum_nonneg fun _ _ => le_max_right _ _
  have h2 : 0 ≤ ∑ s ∈ S, max (W s) 0 := Finset.sum_nonneg fun _ _ => le_max_right _ _
  have h3 : 0 ≤ (1 / 2 - α) * ∑ s ∈ S, max (W s) 0 := mul_nonneg (by linarith) h2
  unfold lowerDil
  linarith

/-- Closed form of the upper erosion bound. This is **not** the closed form printed in
equation (4.31) of the manuscript, which is wrong when `α < 1/2`
(see `Bimonn.upperEro_printed_closed_form_wrong`). -/
theorem upperEro_eq (W : G → ℝ) {Ω S : Finset G} (hSΩ : S ⊆ Ω) (α : ℝ) :
    upperEro W Ω S α = (1 / 2 + α) * ∑ s ∈ S, max (W s) 0 + ∑ k ∈ Ω, min (W k) 0 := by
  have h1 := sum_eq_sum_max_add_sum_min W Ω
  have h2 : ∑ k ∈ Ω \ S, max (W k) 0 + ∑ s ∈ S, max (W s) 0 = ∑ k ∈ Ω, max (W k) 0 :=
    Finset.sum_sdiff hSΩ
  rw [upperEro, lowerDil]
  linarith

/-! ## Both operators in one notation -/

/-- The two elementary morphological operators: dilation `⊕` and erosion `⊖`. -/
inductive Op
  | dil
  | ero

/-- The lower bound `L⋄(W, S, α)`. -/
def lower (op : Op) (W : G → ℝ) (Ω S : Finset G) (hS : S.Nonempty) (α : ℝ) : ℝ :=
  match op with
  | .dil => lowerDil W Ω S α
  | .ero => lowerEro W Ω S hS α

/-- The upper bound `U⋄(W, S, α)`. -/
def upper (op : Op) (W : G → ℝ) (Ω S : Finset G) (hS : S.Nonempty) (α : ℝ) : ℝ :=
  match op with
  | .dil => upperDil W Ω S hS α
  | .ero => upperEro W Ω S α

/-- The bounds of the erosion are the mirror of the bounds of the dilation:
`L⊖ + U⊕ = U⊖ + L⊕ = ∑ k ∈ Ω, W k`. -/
theorem lower_add_upper (W : G → ℝ) (Ω S : Finset G) (hS : S.Nonempty) (α : ℝ) :
    lower Op.ero W Ω S hS α + upper Op.dil W Ω S hS α = ∑ k ∈ Ω, W k ∧
      upper Op.ero W Ω S hS α + lower Op.dil W Ω S hS α = ∑ k ∈ Ω, W k := by
  simp only [lower, upper, lowerEro, upperEro]
  constructor <;> ring

/-! ## Consequences of the activation inequalities -/

/-- If the lower bound is below the upper bound (which holds as soon as some bias is
activated), the weights are positive on the structuring element. -/
theorem weights_pos_of_lower_lt_upper (op : Op) {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1 / 2)
    {W : G → ℝ} {Ω S : Finset G} (hS : S.Nonempty)
    (h : lower op W Ω S hS α < upper op W Ω S hS α) : ∀ s ∈ S, 0 < W s := by
  have hnonneg := lowerDil_nonneg hα' W Ω S
  apply weights_pos_of_upperDil_pos hα hS (Ω := Ω)
  cases op
  · simp only [lower, upper] at h
    linarith
  · simp only [lower, upper, lowerEro, upperEro] at h
    linarith

/-- Theorem 4.1, last part: activated weights are positive on the structuring element. -/
theorem weights_pos_of_activated (op : Op) {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1 / 2)
    {W : G → ℝ} {Ω S : Finset G} (hS : S.Nonempty) {b : ℝ}
    (hL : lower op W Ω S hS α ≤ b) (hU : b < upper op W Ω S hS α) : ∀ s ∈ S, 0 < W s :=
  weights_pos_of_lower_lt_upper op hα hα' hS (lt_of_le_of_lt hL hU)

/-- Theorem 4.1, last part: an activated bias is nonnegative. -/
theorem bias_nonneg_of_activated (op : Op) {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1 / 2)
    {W : G → ℝ} {Ω S : Finset G} (hSΩ : S ⊆ Ω) (hS : S.Nonempty) {b : ℝ}
    (hL : lower op W Ω S hS α ≤ b) (hU : b < upper op W Ω S hS α) : 0 ≤ b := by
  have hnonneg := lowerDil_nonneg hα' W Ω S
  cases op
  · simp only [lower] at hL
    linarith
  · have hpos := weights_pos_of_activated Op.ero hα hα' hS hL hU
    obtain ⟨j, hj, hjmin⟩ := Finset.exists_mem_eq_inf' hS W
    have hWj : 0 < W j := hpos j hj
    have hle : W j ≤ ∑ k ∈ Ω, max (W k) 0 :=
      (le_max_left (W j) 0).trans
        (Finset.single_le_sum (f := fun k => max (W k) 0) (fun _ _ => le_max_right _ _)
          (hSΩ hj))
    have hprod : (1 / 2 + α) * W j ≤ 1 * W j := mul_le_mul_of_nonneg_right (by linarith) hWj.le
    simp only [lower] at hL
    rw [lowerEro_eq, hjmin] at hL
    linarith

/-- For `α < 1/2`, an activated bias is positive. (For `α = 1/2` the bias `0` can be
activated: see `Bimonn.zero_bias_activated`.) -/
theorem bias_pos_of_activated (op : Op) {α : ℝ} (hα : 0 < α) (hα' : α < 1 / 2)
    {W : G → ℝ} {Ω S : Finset G} (hSΩ : S ⊆ Ω) (hS : S.Nonempty) {b : ℝ}
    (hL : lower op W Ω S hS α ≤ b) (hU : b < upper op W Ω S hS α) : 0 < b := by
  have hpos := weights_pos_of_activated op hα hα'.le hS hL hU
  obtain ⟨j, hj, hjmin⟩ := Finset.exists_mem_eq_inf' hS W
  have hWj : 0 < W j := hpos j hj
  cases op
  · have h1 : 0 ≤ ∑ k ∈ Ω \ S, max (W k) 0 := Finset.sum_nonneg fun _ _ => le_max_right _ _
    have h2 : W j ≤ ∑ s ∈ S, max (W s) 0 :=
      (le_max_left (W j) 0).trans
        (Finset.single_le_sum (f := fun k => max (W k) 0) (fun _ _ => le_max_right _ _) hj)
    have h3 : 0 < (1 / 2 - α) * ∑ s ∈ S, max (W s) 0 :=
      mul_pos (by linarith) (lt_of_lt_of_le hWj h2)
    simp only [lower, lowerDil] at hL
    linarith
  · have hle : W j ≤ ∑ k ∈ Ω, max (W k) 0 :=
      (le_max_left (W j) 0).trans
        (Finset.single_le_sum (f := fun k => max (W k) 0) (fun _ _ => le_max_right _ _)
          (hSΩ hj))
    have hprod : (1 / 2 + α) * W j < 1 * W j := mul_lt_mul_of_pos_right (by linarith) hWj
    simp only [lower] at hL
    rw [lowerEro_eq, hjmin] at hL
    linarith

end Bimonn
