/-
Copyright (c) 2026 Théodore Aouad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Théodore Aouad
-/
module

public import Bimonn.Activation
public import Bimonn.Binary
public import Bimonn.BiSE
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Reparametrization functions

Section 4.2.4 of the manuscript: the positive reparametrization of the weights
(Definition 4.9), Propositions 4.11 and 4.12 on the range of the bias (in corrected form), the
projected reparametrization (Definition 4.11), and the dual reparametrization with the dual
BiSE (Definition 4.7, Proposition 4.10, Remark 4.8).

Proposition 4.12 as printed fails for a dilation by the whole support
(see `Bimonn.activated_full_dilation_bias_lt_min`); here the lower bound is proved for
`S ≠ Ω` (dilation) and for `2 ≤ Ω.card` (erosion).

The last section proves the proposition added to the corrected manuscript (December 2026):
the bounds of an activated bias in every case (`0 ≤ b ≤ ∑ W`; `min W ≤ b ≤ ∑ W - min W` when
`S ≠ Ω`; the bounds of the dilation and of the erosion by the whole support), and the symmetric
interval `[min W / 2, ∑ W - min W / 2]`, which meets every nonempty activation interval
(`exists_activated_dil_mem_symInterval`, `exists_activated_ero_mem_symInterval`).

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

/-- The softplus function `f⁺(x) = log (1 + exp x)`. -/
def softplus (x : ℝ) : ℝ := Real.log (1 + Real.exp x)

omit [AddCommGroup G] [DecidableEq G] in
/-- The softplus function is positive. -/
theorem softplus_pos (x : ℝ) : 0 < softplus x :=
  Real.log_pos (by linarith [Real.exp_pos x])

/-- Positive reparametrization of the weights (Definition 4.9). -/
def posWeights (θ : G → ℝ) : G → ℝ := fun k => softplus (θ k)

omit [AddCommGroup G] [DecidableEq G] in
/-- The positively reparametrized weights are positive. -/
theorem posWeights_pos (θ : G → ℝ) (k : G) : 0 < posWeights θ k :=
  softplus_pos (θ k)

omit [AddCommGroup G] in
/-- An activated bias is below the sum of the weights (any real weights). -/
theorem bias_lt_sum_of_activated (op : Op) {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1 / 2) {W : G → ℝ}
    {Ω S : Finset G} (hSΩ : S ⊆ Ω) (hS : S.Nonempty) {b : ℝ}
    (hL : lower op W Ω S hS α ≤ b) (hU : b < upper op W Ω S hS α) : b < ∑ k ∈ Ω, W k := by
  cases op
  · have hpos := weights_pos_of_activated Op.dil hα hα' hS hL hU
    obtain ⟨j, hj, hjmin⟩ := Finset.exists_mem_eq_inf' hS W
    have hWj : 0 < W j := hpos j hj
    have hle : W j ≤ ∑ k ∈ Ω, max (W k) 0 :=
      (le_max_left (W j) 0).trans
        (Finset.single_le_sum (f := fun k => max (W k) 0) (fun _ _ => le_max_right _ _)
          (hSΩ hj))
    have hprod : (1 / 2 + α) * W j ≤ 1 * W j := mul_le_mul_of_nonneg_right (by linarith) hWj.le
    have hsplit := sum_eq_sum_max_add_sum_min W Ω
    simp only [upper, upperDil] at hU
    rw [hjmin] at hU
    linarith
  · have hnonneg := lowerDil_nonneg hα' W Ω S
    simp only [upper, upperEro] at hU
    linarith

omit [AddCommGroup G] in
/-- A bias activated for a dilation by `S` is below the smallest weight of `S`. -/
theorem bias_lt_inf_of_activated_dil {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1 / 2) {W : G → ℝ}
    {Ω S : Finset G} (hS : S.Nonempty) {b : ℝ}
    (hL : lower Op.dil W Ω S hS α ≤ b) (hU : b < upper Op.dil W Ω S hS α) :
    b < S.inf' hS W := by
  have hpos := weights_pos_of_activated Op.dil hα hα' hS hL hU
  obtain ⟨j, hj, hjmin⟩ := Finset.exists_mem_eq_inf' hS W
  have hWj : 0 < S.inf' hS W := by rw [hjmin]; exact hpos j hj
  have hmin := sum_min_zero_nonpos W Ω
  have hprod : (1 / 2 + α) * S.inf' hS W ≤ 1 * S.inf' hS W :=
    mul_le_mul_of_nonneg_right (by linarith) hWj.le
  simp only [upper, upperDil] at hU
  linarith

omit [AddCommGroup G] in
/-- Proposition 4.12, lower bound, dilation: needs `S ≠ Ω`. -/
theorem inf_le_bias_of_activated_dil {α : ℝ} (hα' : α ≤ 1 / 2) {W : G → ℝ} {Ω S : Finset G}
    (hW : ∀ k ∈ Ω, 0 ≤ W k) (hSΩ : S ⊆ Ω) (hS : S.Nonempty) (hne : S ≠ Ω) {b : ℝ}
    (hL : lower Op.dil W Ω S hS α ≤ b) : Ω.inf' (hS.mono hSΩ) W ≤ b := by
  obtain ⟨k, hkΩ, hkS⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.2 ⟨hSΩ, hne⟩)
  have hk : k ∈ Ω \ S := Finset.mem_sdiff.2 ⟨hkΩ, hkS⟩
  have h1 : Ω.inf' (hS.mono hSΩ) W ≤ W k := Finset.inf'_le W hkΩ
  have h2 : max (W k) 0 = W k := max_eq_left (hW k hkΩ)
  have h3 : max (W k) 0 ≤ ∑ j ∈ Ω \ S, max (W j) 0 :=
    Finset.single_le_sum (f := fun j => max (W j) 0) (fun _ _ => le_max_right _ _) hk
  have h4 : 0 ≤ ∑ s ∈ S, max (W s) 0 := Finset.sum_nonneg fun _ _ => le_max_right _ _
  have h5 : 0 ≤ (1 / 2 - α) * ∑ s ∈ S, max (W s) 0 := mul_nonneg (by linarith) h4
  simp only [lower, lowerDil] at hL
  linarith

omit [AddCommGroup G] in
/-- Proposition 4.12, lower bound, erosion: needs at least two points in the support. -/
theorem inf_le_bias_of_activated_ero {α : ℝ} (hα' : α ≤ 1 / 2) {W : G → ℝ} {Ω S : Finset G}
    (hW : ∀ k ∈ Ω, 0 ≤ W k) (hSΩ : S ⊆ Ω) (hS : S.Nonempty) (hcard : 2 ≤ Ω.card) {b : ℝ}
    (hL : lower Op.ero W Ω S hS α ≤ b) : Ω.inf' (hS.mono hSΩ) W ≤ b := by
  obtain ⟨j, hj, hjmin⟩ := Finset.exists_mem_eq_inf' hS W
  have hjΩ : j ∈ Ω := hSΩ hj
  have hcard' : 0 < (Ω.erase j).card := by
    rw [Finset.card_erase_of_mem hjΩ]
    omega
  obtain ⟨k, hk⟩ := Finset.card_pos.1 hcard'
  have hkj : k ≠ j := (Finset.mem_erase.1 hk).1
  have hkΩ : k ∈ Ω := (Finset.mem_erase.1 hk).2
  have hsub : ({j, k} : Finset G) ⊆ Ω := by
    intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact hjΩ
    · rw [Finset.mem_singleton.1 hy]; exact hkΩ
  have hpair : ∑ y ∈ ({j, k} : Finset G), max (W y) 0 ≤ ∑ y ∈ Ω, max (W y) 0 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => le_max_right _ _
  rw [Finset.sum_pair (Ne.symm hkj)] at hpair
  have h1 : Ω.inf' (hS.mono hSΩ) W ≤ W k := Finset.inf'_le W hkΩ
  have h2 : W k ≤ max (W k) 0 := le_max_left _ _
  have h3 : W j ≤ max (W j) 0 := le_max_left _ _
  have hprod : (1 / 2 + α) * W j ≤ 1 * W j :=
    mul_le_mul_of_nonneg_right (by linarith) (hW j hjΩ)
  simp only [lower] at hL
  rw [lowerEro_eq, hjmin] at hL
  linarith

omit [AddCommGroup G] in
/-- With a bias at least the smallest weight, the dilation by the whole support is never
activated. -/
theorem not_activated_full_dilation_of_inf_le {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1 / 2)
    {W : G → ℝ} {Ω : Finset G} (hΩ : Ω.Nonempty) {b : ℝ} (hb : Ω.inf' hΩ W ≤ b) :
    ¬ (lower Op.dil W Ω Ω hΩ α ≤ b ∧ b < upper Op.dil W Ω Ω hΩ α) := by
  rintro ⟨hL, hU⟩
  have := bias_lt_inf_of_activated_dil hα hα' hΩ hL hU
  linarith

omit [DecidableEq G] in
/-- Proposition 4.11, high bias: if the bias is above the sum of the (nonnegative) weights,
the output is below 1/2 everywhere, for every image with values in [0, 1]. -/
theorem bise_lt_half_of_sum_lt (ξ : SmoothThreshold) {W : G → ℝ} {Ω : Finset G}
    (hW : ∀ k ∈ Ω, 0 ≤ W k) {b p : ℝ} (hp : 0 < p) (hb : ∑ k ∈ Ω, W k < b) {I : G → ℝ}
    (hI : ∀ y, 0 ≤ I y ∧ I y ≤ 1) (x : G) : bise ξ W Ω b p I x < 1 / 2 := by
  have hconv : conv I W Ω x ≤ ∑ k ∈ Ω, W k :=
    Finset.sum_le_sum fun k hk => mul_le_of_le_one_left (hW k hk) (hI _).2
  rw [bise, ξ.lt_half_iff]
  exact mul_neg_of_pos_of_neg hp (by linarith)

omit [DecidableEq G] in
/-- Proposition 4.11, low bias: if the bias is below the smallest weight, the output is above
1/2 on the dilation of the input by the whole support. -/
theorem half_lt_bise_of_lt_inf (ξ : SmoothThreshold) {W : G → ℝ} {Ω : Finset G}
    (hW : ∀ k ∈ Ω, 0 ≤ W k) (hΩ : Ω.Nonempty) {b p : ℝ} (hp : 0 < p) (hb : b < Ω.inf' hΩ W)
    {X : Set G} {x : G} (hx : x ∈ dilation X Ω) : 1 / 2 < bise ξ W Ω b p (indicator X) x := by
  obtain ⟨k, hk, hxk⟩ := hx
  rw [half_lt_bise_iff ξ hp]
  have hterm : indicator X (x - k) * W k = W k := by
    rw [indicator_of_mem hxk, one_mul]
  have hind : ∀ j ∈ Ω, 0 ≤ indicator X (x - j) * W j := by
    intro j hj
    refine mul_nonneg ?_ (hW j hj)
    unfold indicator
    split_ifs <;> norm_num
  have hle : indicator X (x - k) * W k ≤ conv (indicator X) W Ω x :=
    Finset.single_le_sum (f := fun j => indicator X (x - j) * W j) hind hk
  have h1 : Ω.inf' hΩ W ≤ W k := Finset.inf'_le W hk
  linarith

omit [DecidableEq G] in
/-- For `0 ≤ b < min W`, the thresholded output is exactly the dilation by the whole support. -/
theorem binarize_bise_indicator_of_lt_inf (ξ : SmoothThreshold) {W : G → ℝ} {Ω : Finset G}
    (hW : ∀ k ∈ Ω, 0 ≤ W k) (hΩ : Ω.Nonempty) {b p : ℝ} (hp : 0 < p) (hb0 : 0 ≤ b)
    (hb : b < Ω.inf' hΩ W) (X : Set G) :
    binarize (bise ξ W Ω b p (indicator X)) = dilation X Ω := by
  classical
  have hequiv := (binary_dilation_equiv_of_nonneg hW (Finset.Subset.refl Ω) hΩ b).2
    ⟨by rw [Finset.sdiff_self, Finset.sum_empty]; exact hb0, hb⟩ X
  ext x
  rw [mem_binarize, half_lt_bise_iff ξ hp]
  exact (Set.ext_iff.1 hequiv x).symm

/-- The bias of the projected reparametrization (Definition 4.11): the softplus of the
parameter, clipped to `[min W, ∑ W]`. -/
def clampBias (W : G → ℝ) (Ω : Finset G) (hΩ : Ω.Nonempty) (β : ℝ) : ℝ :=
  max (Ω.inf' hΩ W) (min (softplus β) (∑ k ∈ Ω, W k))

omit [AddCommGroup G] [DecidableEq G] in
/-- The clipped bias lies in `[min W, ∑ W]`. -/
theorem clampBias_mem {W : G → ℝ} {Ω : Finset G} (hW : ∀ k ∈ Ω, 0 ≤ W k) (hΩ : Ω.Nonempty)
    (β : ℝ) : Ω.inf' hΩ W ≤ clampBias W Ω hΩ β ∧ clampBias W Ω hΩ β ≤ ∑ k ∈ Ω, W k := by
  refine ⟨le_max_left _ _, max_le ?_ (min_le_right _ _)⟩
  obtain ⟨j, hj, hjmin⟩ := Finset.exists_mem_eq_inf' hΩ W
  rw [hjmin]
  exact Finset.single_le_sum (f := W) hW hj

omit [AddCommGroup G] in
/-- With the clipped bias, the dilation by the whole support is never activated. -/
theorem not_activated_full_dilation_clampBias {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1 / 2)
    {W : G → ℝ} {Ω : Finset G} (hΩ : Ω.Nonempty) (β : ℝ) :
    ¬ (lower Op.dil W Ω Ω hΩ α ≤ clampBias W Ω hΩ β ∧
      clampBias W Ω hΩ β < upper Op.dil W Ω Ω hΩ α) :=
  not_activated_full_dilation_of_inf_le hα hα' hΩ (le_max_left _ _)

omit [AddCommGroup G] [DecidableEq G] in
/-- The normalization of the dual reparametrization: `g(W) = K * W / ∑ W`. -/
def normalizeWeights (K : ℝ) (W : G → ℝ) (Ω : Finset G) : G → ℝ :=
  fun k => K * W k / ∑ j ∈ Ω, W j

omit [AddCommGroup G] [DecidableEq G] in
/-- The normalized weights sum to `K`. -/
theorem sum_normalizeWeights (K : ℝ) (W : G → ℝ) (Ω : Finset G) (h : ∑ j ∈ Ω, W j ≠ 0) :
    ∑ k ∈ Ω, normalizeWeights K W Ω k = K := by
  have hterm : ∀ k ∈ Ω, normalizeWeights K W Ω k = K / (∑ j ∈ Ω, W j) * W k := by
    intro k _
    simp only [normalizeWeights]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  field_simp

omit [DecidableEq G] in
/-- The dual BiSE (Definition 4.7): a BiSE whose weights are normalized to sum to `K`. -/
def dualBise (ξ : SmoothThreshold) (K : ℝ) (W : G → ℝ) (Ω : Finset G) (b p : ℝ) (I : G → ℝ)
    (x : G) : ℝ :=
  bise ξ (normalizeWeights K W Ω) Ω b p I x

omit [DecidableEq G] in
/-- Proposition 4.10 (dual BiSE duality). -/
theorem dualBise_one_sub (ξ : SmoothThreshold) (K : ℝ) (W : G → ℝ) (Ω : Finset G) (b p : ℝ)
    (I : G → ℝ) (x : G) (h : ∑ j ∈ Ω, W j ≠ 0) :
    dualBise ξ K W Ω b p (fun y => 1 - I y) x = 1 - dualBise ξ K W Ω (K - b) p I x := by
  unfold dualBise
  rw [bise_one_sub, sum_normalizeWeights K W Ω h]

omit [AddCommGroup G] in
/-- Remark 4.8, dilation: when the weights sum to `K`, an activated bias is below `K / 2`. -/
theorem bias_lt_half_of_activated_dil_of_sum_eq {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1 / 2)
    {W : G → ℝ} {Ω S : Finset G} (hSΩ : S ⊆ Ω) (hS : S.Nonempty) (hcard : 2 ≤ S.card) {K b : ℝ}
    (hK : ∑ k ∈ Ω, W k = K) (hL : lower Op.dil W Ω S hS α ≤ b)
    (hU : b < upper Op.dil W Ω S hS α) : b < K / 2 := by
  have h := bias_lt_half_sum_of_activated_dil hα hα' hSΩ hS hcard hL hU
  rw [hK] at h
  linarith

omit [AddCommGroup G] in
/-- Remark 4.8, erosion. -/
theorem half_le_bias_of_activated_ero_of_sum_eq {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1 / 2)
    {W : G → ℝ} {Ω S : Finset G} (hSΩ : S ⊆ Ω) (hS : S.Nonempty) (hcard : 2 ≤ S.card) {K b : ℝ}
    (hK : ∑ k ∈ Ω, W k = K) (hL : lower Op.ero W Ω S hS α ≤ b)
    (hU : b < upper Op.ero W Ω S hS α) : K / 2 ≤ b := by
  have h := half_sum_le_bias_of_activated_ero hα hα' hSΩ hS hcard hL hU
  rw [hK] at h
  linarith

/-! ## General bounds of an activated bias, and the symmetric interval -/

omit [AddCommGroup G] [DecidableEq G] in
private lemma sum_min_zero_of_nonneg {W : G → ℝ} {Ω : Finset G} (hW : ∀ k ∈ Ω, 0 ≤ W k) :
    ∑ k ∈ Ω, min (W k) 0 = 0 :=
  Finset.sum_eq_zero fun k hk => min_eq_right (hW k hk)

omit [AddCommGroup G] [DecidableEq G] in
private lemma sum_max_zero_of_nonneg {W : G → ℝ} {Ω : Finset G} (hW : ∀ k ∈ Ω, 0 ≤ W k) :
    ∑ k ∈ Ω, max (W k) 0 = ∑ k ∈ Ω, W k :=
  Finset.sum_congr rfl fun k hk => max_eq_left (hW k hk)

omit [AddCommGroup G] [DecidableEq G] in
private lemma upperDil_of_nonneg {W : G → ℝ} {Ω S : Finset G} (hW : ∀ k ∈ Ω, 0 ≤ W k)
    (hS : S.Nonempty) (α : ℝ) : upperDil W Ω S hS α = (1 / 2 + α) * S.inf' hS W := by
  unfold upperDil
  rw [sum_min_zero_of_nonneg hW, add_zero]

omit [AddCommGroup G] in
private lemma lowerDil_of_nonneg {W : G → ℝ} {Ω S : Finset G} (hW : ∀ k ∈ Ω, 0 ≤ W k)
    (hSΩ : S ⊆ Ω) (α : ℝ) :
    lowerDil W Ω S α = ∑ k ∈ Ω, W k - (1 / 2 + α) * ∑ s ∈ S, W s := by
  unfold lowerDil
  rw [sum_max_zero_of_nonneg (fun k hk => hW k (Finset.sdiff_subset hk)),
    sum_max_zero_of_nonneg (fun k hk => hW k (hSΩ hk)),
    ← Finset.sum_sdiff hSΩ (f := W)]
  ring

omit [AddCommGroup G] in
/-- With nonnegative weights, a bias above the lower bound is nonnegative. -/
theorem bias_nonneg_of_lower_le (op : Op) {α : ℝ} (hα' : α ≤ 1 / 2) {W : G → ℝ}
    {Ω S : Finset G} (hW : ∀ k ∈ Ω, 0 ≤ W k) (hSΩ : S ⊆ Ω) (hS : S.Nonempty) {b : ℝ}
    (hL : lower op W Ω S hS α ≤ b) : 0 ≤ b := by
  cases op
  · exact le_trans (lowerDil_nonneg hα' W Ω S) hL
  · obtain ⟨j, hj, hjmin⟩ := Finset.exists_mem_eq_inf' hS W
    have h1 : W j ≤ ∑ k ∈ Ω, W k := Finset.single_le_sum hW (hSΩ hj)
    have h2 : 0 ≤ W j := hW j (hSΩ hj)
    simp only [lower, lowerEro] at hL
    rw [upperDil_of_nonneg hW, hjmin] at hL
    nlinarith

omit [AddCommGroup G] in
/-- With nonnegative weights, a bias below the upper bound is at most the sum of the weights. -/
theorem bias_le_sum_of_le_upper (op : Op) {α : ℝ} (hα' : α ≤ 1 / 2) {W : G → ℝ}
    {Ω S : Finset G} (hW : ∀ k ∈ Ω, 0 ≤ W k) (hSΩ : S ⊆ Ω) (hS : S.Nonempty) {b : ℝ}
    (hU : b ≤ upper op W Ω S hS α) : b ≤ ∑ k ∈ Ω, W k := by
  cases op
  · obtain ⟨j, hj, hjmin⟩ := Finset.exists_mem_eq_inf' hS W
    have h1 : W j ≤ ∑ k ∈ Ω, W k := Finset.single_le_sum hW (hSΩ hj)
    have h2 : 0 ≤ W j := hW j (hSΩ hj)
    simp only [upper] at hU
    rw [upperDil_of_nonneg hW, hjmin] at hU
    nlinarith
  · have := lowerDil_nonneg hα' W Ω S (α := α)
    simp only [upper, upperEro] at hU
    linarith

omit [AddCommGroup G] in
/-- Dilation by `S ≠ Ω`: an activated bias is at most `∑ W - min W`. -/
theorem bias_le_sum_sub_inf_of_activated_dil {α : ℝ} (hα' : α ≤ 1 / 2)
    {W : G → ℝ} {Ω S : Finset G} (hW : ∀ k ∈ Ω, 0 ≤ W k) (hSΩ : S ⊆ Ω) (hS : S.Nonempty)
    (hne : S ≠ Ω) {b : ℝ} (hU : b ≤ upper Op.dil W Ω S hS α) :
    b ≤ ∑ k ∈ Ω, W k - Ω.inf' (hS.mono hSΩ) W := by
  obtain ⟨k, hkΩ, hkS⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.2 ⟨hSΩ, hne⟩)
  obtain ⟨j, hj, hjmin⟩ := Finset.exists_mem_eq_inf' hS W
  have hjk : j ≠ k := fun h => hkS (h ▸ hj)
  have h2 : 0 ≤ W j := hW j (hSΩ hj)
  have h3 : W j + W k ≤ ∑ i ∈ Ω, W i := by
    have := Finset.sum_le_sum_of_subset_of_nonneg (f := W) (s := {j, k}) (t := Ω)
      (by intro x hx; rcases Finset.mem_insert.1 hx with rfl | hx
          · exact hSΩ hj
          · rw [Finset.mem_singleton.1 hx]; exact hkΩ)
      (fun i hi _ => hW i hi)
    rwa [Finset.sum_pair hjk] at this
  have h4 : Ω.inf' (hS.mono hSΩ) W ≤ W k := Finset.inf'_le W hkΩ
  simp only [upper] at hU
  rw [upperDil_of_nonneg hW, hjmin] at hU
  nlinarith

omit [AddCommGroup G] in
/-- Erosion by `S ≠ Ω`: an activated bias is at most `∑ W - min W`. -/
theorem bias_le_sum_sub_inf_of_activated_ero {α : ℝ} (hα' : α ≤ 1 / 2)
    {W : G → ℝ} {Ω S : Finset G} (hW : ∀ k ∈ Ω, 0 ≤ W k) (hSΩ : S ⊆ Ω) (hS : S.Nonempty)
    (hne : S ≠ Ω) {b : ℝ} (hU : b ≤ upper Op.ero W Ω S hS α) :
    b ≤ ∑ k ∈ Ω, W k - Ω.inf' (hS.mono hSΩ) W := by
  obtain ⟨k, hkΩ, hkS⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.2 ⟨hSΩ, hne⟩)
  have hk : k ∈ Ω \ S := Finset.mem_sdiff.2 ⟨hkΩ, hkS⟩
  have h1 : Ω.inf' (hS.mono hSΩ) W ≤ W k := Finset.inf'_le W hkΩ
  have h2 : max (W k) 0 = W k := max_eq_left (hW k hkΩ)
  have h3 : max (W k) 0 ≤ ∑ j ∈ Ω \ S, max (W j) 0 :=
    Finset.single_le_sum (f := fun j => max (W j) 0) (fun _ _ => le_max_right _ _) hk
  have h4 : 0 ≤ ∑ s ∈ S, max (W s) 0 := Finset.sum_nonneg fun _ _ => le_max_right _ _
  have h5 : 0 ≤ (1 / 2 - α) * ∑ s ∈ S, max (W s) 0 := mul_nonneg (by linarith) h4
  simp only [upper, upperEro, lowerDil] at hU
  linarith

omit [AddCommGroup G] in
/-- Bounds of the dilation by the whole support, nonnegative weights. -/
theorem lower_dil_full {W : G → ℝ} {Ω : Finset G} (hW : ∀ k ∈ Ω, 0 ≤ W k) (hΩ : Ω.Nonempty)
    (α : ℝ) : lower Op.dil W Ω Ω hΩ α = (1 / 2 - α) * ∑ k ∈ Ω, W k := by
  simp only [lower, lowerDil, Finset.sdiff_self, Finset.sum_empty, zero_add]
  rw [sum_max_zero_of_nonneg hW]

omit [AddCommGroup G] in
theorem upper_dil_full {W : G → ℝ} {Ω : Finset G} (hW : ∀ k ∈ Ω, 0 ≤ W k) (hΩ : Ω.Nonempty)
    (α : ℝ) : upper Op.dil W Ω Ω hΩ α = (1 / 2 + α) * Ω.inf' hΩ W :=
  upperDil_of_nonneg hW hΩ α

omit [AddCommGroup G] in
/-- Bounds of the erosion by the whole support, nonnegative weights. -/
theorem lower_ero_full {W : G → ℝ} {Ω : Finset G} (hW : ∀ k ∈ Ω, 0 ≤ W k) (hΩ : Ω.Nonempty)
    (α : ℝ) : lower Op.ero W Ω Ω hΩ α = ∑ k ∈ Ω, W k - (1 / 2 + α) * Ω.inf' hΩ W := by
  simp only [lower, lowerEro]
  rw [upperDil_of_nonneg hW]

omit [AddCommGroup G] in
theorem upper_ero_full {W : G → ℝ} {Ω : Finset G} (hW : ∀ k ∈ Ω, 0 ≤ W k) (hΩ : Ω.Nonempty)
    (α : ℝ) : upper Op.ero W Ω Ω hΩ α = (1 / 2 + α) * ∑ k ∈ Ω, W k := by
  simp only [upper, upperEro, lowerDil, Finset.sdiff_self, Finset.sum_empty, zero_add]
  rw [sum_max_zero_of_nonneg hW]
  ring

omit [AddCommGroup G] in
/-- Symmetric interval, dilation: with positive weights, if the activation interval of the
dilation by `S` is nonempty, it contains a bias in `[min W / 2, ∑ W - min W / 2]`. -/
theorem exists_activated_dil_mem_symInterval {α : ℝ} (hα : 0 < α)
    {W : G → ℝ} {Ω S : Finset G} (hW : ∀ k ∈ Ω, 0 < W k) (hSΩ : S ⊆ Ω) (hS : S.Nonempty)
    (hLU : lower Op.dil W Ω S hS α < upper Op.dil W Ω S hS α) :
    ∃ b : ℝ, lower Op.dil W Ω S hS α ≤ b ∧ b < upper Op.dil W Ω S hS α ∧
      Ω.inf' (hS.mono hSΩ) W / 2 ≤ b ∧ b ≤ ∑ k ∈ Ω, W k - Ω.inf' (hS.mono hSΩ) W / 2 := by
  have hW' : ∀ k ∈ Ω, 0 ≤ W k := fun k hk => (hW k hk).le
  obtain ⟨j, hj, hjmin⟩ := Finset.exists_mem_eq_inf' hS W
  have hmpos : 0 < Ω.inf' (hS.mono hSΩ) W := (Finset.lt_inf'_iff _).2 hW
  have hmle : Ω.inf' (hS.mono hSΩ) W ≤ S.inf' hS W := Finset.inf'_mono W hSΩ hS
  have hjs : W j ≤ ∑ s ∈ S, W s := Finset.single_le_sum (fun i hi => hW' i (hSΩ hi)) hj
  have hjΩ : W j ≤ ∑ s ∈ Ω, W s := Finset.single_le_sum hW' (hSΩ hj)
  have hup : upper Op.dil W Ω S hS α = (1 / 2 + α) * S.inf' hS W := upperDil_of_nonneg hW' hS α
  have hlo : lower Op.dil W Ω S hS α = ∑ k ∈ Ω, W k - (1 / 2 + α) * ∑ s ∈ S, W s :=
    lowerDil_of_nonneg hW' hSΩ α
  set m := Ω.inf' (hS.mono hSΩ) W with hm
  refine ⟨max (lower Op.dil W Ω S hS α) (m / 2), le_max_left _ _, ?_, le_max_right _ _, ?_⟩
  · refine max_lt hLU ?_
    rw [hup]
    nlinarith
  · refine max_le ?_ ?_
    · rw [hlo]
      rw [hjmin] at hmle
      nlinarith
    · rw [hjmin] at hmle
      linarith

omit [AddCommGroup G] in
/-- Symmetric interval, erosion (large threshold). -/
theorem exists_activated_ero_mem_symInterval {α : ℝ} (hα : 0 < α)
    {W : G → ℝ} {Ω S : Finset G} (hW : ∀ k ∈ Ω, 0 < W k) (hSΩ : S ⊆ Ω) (hS : S.Nonempty)
    (hLU : lower Op.ero W Ω S hS α < upper Op.ero W Ω S hS α) :
    ∃ b : ℝ, lower Op.ero W Ω S hS α < b ∧ b ≤ upper Op.ero W Ω S hS α ∧
      Ω.inf' (hS.mono hSΩ) W / 2 ≤ b ∧ b ≤ ∑ k ∈ Ω, W k - Ω.inf' (hS.mono hSΩ) W / 2 := by
  simp only [lower, upper, lowerEro, upperEro] at hLU ⊢
  obtain ⟨b, h1, h2, h3, h4⟩ := exists_activated_dil_mem_symInterval hα hW hSΩ hS
    (by simp only [lower, upper]; linarith)
  simp only [lower, upper] at h1 h2
  refine ⟨∑ k ∈ Ω, W k - b, by linarith, by linarith, by linarith, by linarith⟩

end Bimonn
