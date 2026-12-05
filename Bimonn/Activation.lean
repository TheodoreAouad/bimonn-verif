/-
Copyright (c) 2026 Théodore Aouad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Théodore Aouad
-/
module

public import Bimonn.Equivalence

/-!
# Properties of the activation inequalities

Section 4.1.3 of the manuscript. Weights and bias `(W, b)` are *activated* for `(α, S, ⋄)` when
`L⋄(W, S, α) ≤ b < U⋄(W, S, α)` (the strict threshold of Theorem 4.1).

## Main results

* `apply_eq_of_activated`, `unicity_of_activated`: Proposition 4.4 (unicity of activation).
* `bias_lt_half_sum_of_activated_dil`, `half_sum_le_bias_of_activated_ero`: Proposition 4.5.
* `activated_dil_iff_activated_ero`, `forall_dilation_iff_forall_erosion`: Proposition 4.6
  (duality of the activation).
* `thresholded_conv_eq_of_binarize_eq`: Proposition 4.7.
* `thresholded_conv_dual`: Corollary 4.1 (the two thresholded convolutions are dual).
* `exists_activated_iff`: Proposition 4.8 (when is the activated set nonempty), with a strict
  inequality; `zero_weights_closed_bounds` shows why one strict inequality is needed.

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

/-! ## Proposition 4.4: unicity of activation -/

omit [DecidableEq G] in
theorem mem_dilation_singleton {S : Finset G} {x y : G} :
    y ∈ dilation {x} S ↔ y - x ∈ S := by
  constructor
  · rintro ⟨s, hs, hy⟩
    have h : y - s = x := hy
    have h' : y - x = s := by rw [← h, sub_sub_cancel]
    rwa [h']
  · intro h
    exact ⟨y - x, h, Set.mem_singleton_iff.2 (sub_sub_cancel y x)⟩

omit [DecidableEq G] in
theorem mem_erosion_singleton {S : Finset G} {x y : G} :
    y ∈ erosion {x} S ↔ ∀ s ∈ S, y = x + s := by
  constructor
  · intro h s hs
    have h' : y - s = x := h s hs
    rw [← h', sub_add_cancel]
  · intro h s hs
    have h' : y - s = x := by rw [h s hs, add_sub_cancel_right]
    exact h'

omit [DecidableEq G] in
/-- A dilation determines its structuring element. -/
theorem eq_of_dilation_eq {S S' : Finset G} (h : ∀ X : Set G, dilation X S = dilation X S') :
    S = S' := by
  ext s
  have h0 := h {0}
  have h1 : s ∈ dilation ({0} : Set G) S ↔ s ∈ dilation ({0} : Set G) S' := by rw [h0]
  rwa [mem_dilation_singleton, mem_dilation_singleton, sub_zero] at h1

omit [DecidableEq G] in
/-- An erosion determines its structuring element. -/
theorem eq_of_erosion_eq {S S' : Finset G} (h : ∀ X : Set G, erosion X S = erosion X S') :
    S = S' := by
  apply eq_of_dilation_eq
  intro X
  rw [dilation_eq_compl_erosion_compl, dilation_eq_compl_erosion_compl, h Xᶜ]

/-- **Proposition 4.4, first part.** If `(W, b)` is activated for `(α, S, ⋄)` and for
`(α, S', ⋄')`, the two morphological operators coincide on every binary image. -/
theorem apply_eq_of_activated (op op' : Op) {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1 / 2) (W : G → ℝ)
    {Ω S S' : Finset G} (hSΩ : S ⊆ Ω) (hS : S.Nonempty) (hSΩ' : S' ⊆ Ω) (hS' : S'.Nonempty)
    {b : ℝ} (hL : lower op W Ω S hS α ≤ b) (hU : b < upper op W Ω S hS α)
    (hL' : lower op' W Ω S' hS' α ≤ b) (hU' : b < upper op' W Ω S' hS' α) (X : Set G) :
    op.apply X S = op'.apply X S' := by
  have hI : AlmostBinary α (indicator X) := (almostBinary_indicator X).mono hα'
  have h := (morpho_equiv_strict op hα hα' W hSΩ hS b).2 ⟨hL, hU⟩ (indicator X) hI
  have h' := (morpho_equiv_strict op' hα hα' W hSΩ' hS' b).2 ⟨hL', hU'⟩ (indicator X) hI
  rw [binarize_indicator] at h h'
  rw [h, h']

omit [DecidableEq G] in
/-- A dilation by at least two points is never an erosion. -/
theorem dilation_ne_erosion {S S' : Finset G} (hcard : 1 < S.card) (hS' : S'.Nonempty) :
    ¬ ∀ X : Set G, dilation X S = erosion X S' := by
  intro h
  obtain ⟨s₁, hs₁, s₂, hs₂, hne⟩ := Finset.one_lt_card.1 hcard
  obtain ⟨s', hs'⟩ := hS'
  have h0 := h {0}
  have m₁ : s₁ ∈ dilation ({0} : Set G) S := mem_dilation_singleton.2 (by rwa [sub_zero])
  have m₂ : s₂ ∈ dilation ({0} : Set G) S := mem_dilation_singleton.2 (by rwa [sub_zero])
  rw [h0] at m₁ m₂
  have e₁ := mem_erosion_singleton.1 m₁ s' hs'
  have e₂ := mem_erosion_singleton.1 m₂ s' hs'
  exact hne (e₁.trans e₂.symm)

omit [DecidableEq G] in
/-- An erosion by at least two points is never a dilation. -/
theorem erosion_ne_dilation {S S' : Finset G} (hcard : 1 < S.card) (hS' : S'.Nonempty) :
    ¬ ∀ X : Set G, erosion X S = dilation X S' := by
  intro h
  obtain ⟨s₁, hs₁, s₂, hs₂, hne⟩ := Finset.one_lt_card.1 hcard
  obtain ⟨s', hs'⟩ := hS'
  have h0 := h {0}
  have m : s' ∈ dilation ({0} : Set G) S' := mem_dilation_singleton.2 (by rwa [sub_zero])
  rw [← h0] at m
  have e₁ := mem_erosion_singleton.1 m s₁ hs₁
  have e₂ := mem_erosion_singleton.1 m s₂ hs₂
  rw [zero_add] at e₁ e₂
  exact hne (e₁.symm.trans e₂)

/-- **Proposition 4.4 (unicity of activation).** If `(W, b)` is activated for `(α, S, ⋄)` and
for `(α, S', ⋄')`, and `S` has at least two points, then `⋄ = ⋄'` and `S = S'`. -/
theorem unicity_of_activated (op op' : Op) {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1 / 2) (W : G → ℝ)
    {Ω S S' : Finset G} (hSΩ : S ⊆ Ω) (hS : S.Nonempty) (hSΩ' : S' ⊆ Ω) (hS' : S'.Nonempty)
    {b : ℝ} (hL : lower op W Ω S hS α ≤ b) (hU : b < upper op W Ω S hS α)
    (hL' : lower op' W Ω S' hS' α ≤ b) (hU' : b < upper op' W Ω S' hS' α)
    (hcard : 1 < S.card) : op = op' ∧ S = S' := by
  have h := apply_eq_of_activated op op' hα hα' W hSΩ hS hSΩ' hS' hL hU hL' hU'
  cases op <;> cases op'
  · exact ⟨rfl, eq_of_dilation_eq h⟩
  · exact absurd h (dilation_ne_erosion hcard hS')
  · exact absurd h (erosion_ne_dilation hcard hS')
  · exact ⟨rfl, eq_of_erosion_eq h⟩

/-! ## Proposition 4.5: the bias and half the sum of the weights -/

omit [AddCommGroup G] [DecidableEq G] in
/-- With at least two points in `S` and positive weights on `S`, the upper dilation bound is at
most half the sum of the weights. -/
theorem upperDil_le_half_sum {α : ℝ} (hα' : α ≤ 1 / 2) {W : G → ℝ} {Ω S : Finset G}
    (hSΩ : S ⊆ Ω) (hS : S.Nonempty) (hcard : 2 ≤ S.card) (hpos : ∀ s ∈ S, 0 < W s) :
    upperDil W Ω S hS α ≤ 1 / 2 * ∑ k ∈ Ω, W k := by
  classical
  obtain ⟨j, hj, hjmin⟩ := Finset.exists_mem_eq_inf' hS W
  have hWj : 0 < W j := hpos j hj
  have hsum : ∑ k ∈ Ω \ S, W k + ∑ s ∈ S, W s = ∑ k ∈ Ω, W k := Finset.sum_sdiff hSΩ
  have hmin : ∑ k ∈ Ω \ S, min (W k) 0 + ∑ s ∈ S, min (W s) 0 = ∑ k ∈ Ω, min (W k) 0 :=
    Finset.sum_sdiff hSΩ
  have hminS : ∑ s ∈ S, min (W s) 0 = 0 :=
    Finset.sum_eq_zero fun s hs => min_eq_right (hpos s hs).le
  have hout : ∑ k ∈ Ω \ S, min (W k) 0 ≤ ∑ k ∈ Ω \ S, 1 / 2 * W k := by
    apply Finset.sum_le_sum
    intro k _
    rcases le_total (W k) 0 with hw | hw
    · rw [min_eq_left hw]
      linarith
    · rw [min_eq_right hw]
      linarith
  rw [← Finset.mul_sum] at hout
  have hcardsum : (S.card : ℝ) * W j ≤ ∑ s ∈ S, W s := by
    have := Finset.card_nsmul_le_sum S W (W j) fun s hs => hjmin ▸ Finset.inf'_le W hs
    rwa [nsmul_eq_mul] at this
  have h2 : (2 : ℝ) ≤ S.card := by exact_mod_cast hcard
  have h2W : 2 * W j ≤ (S.card : ℝ) * W j := mul_le_mul_of_nonneg_right h2 hWj.le
  have hprod : (1 / 2 + α) * W j ≤ 1 * W j := mul_le_mul_of_nonneg_right (by linarith) hWj.le
  rw [upperDil, hjmin]
  linarith

omit [AddCommGroup G] in
/-- **Proposition 4.5, dilation.** If `(W, b)` is activated for a dilation by at least two
points, the bias is below half the sum of the weights. -/
theorem bias_lt_half_sum_of_activated_dil {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1 / 2) {W : G → ℝ}
    {Ω S : Finset G} (hSΩ : S ⊆ Ω) (hS : S.Nonempty) (hcard : 2 ≤ S.card) {b : ℝ}
    (hL : lower Op.dil W Ω S hS α ≤ b) (hU : b < upper Op.dil W Ω S hS α) :
    b < 1 / 2 * ∑ k ∈ Ω, W k :=
  lt_of_lt_of_le hU
    (upperDil_le_half_sum hα' hSΩ hS hcard (weights_pos_of_activated Op.dil hα hα' hS hL hU))

omit [AddCommGroup G] in
/-- **Proposition 4.5, erosion.** If `(W, b)` is activated for an erosion by at least two
points, the bias is above half the sum of the weights. -/
theorem half_sum_le_bias_of_activated_ero {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1 / 2) {W : G → ℝ}
    {Ω S : Finset G} (hSΩ : S ⊆ Ω) (hS : S.Nonempty) (hcard : 2 ≤ S.card) {b : ℝ}
    (hL : lower Op.ero W Ω S hS α ≤ b) (hU : b < upper Op.ero W Ω S hS α) :
    1 / 2 * ∑ k ∈ Ω, W k ≤ b := by
  have h := upperDil_le_half_sum hα' hSΩ hS hcard
    (weights_pos_of_activated Op.ero hα hα' hS hL hU)
  have hL' : ∑ k ∈ Ω, W k - upperDil W Ω S hS α ≤ b := hL
  linarith

/-! ## Proposition 4.6: duality of the activation -/

omit [AddCommGroup G] in
/-- **Proposition 4.6, on the bounds.** `(W, b)` satisfies the dilation inequalities with the
strict threshold if and only if `(W, ∑ W - b)` satisfies the erosion inequalities with the
large threshold. -/
theorem activated_dil_iff_activated_ero (W : G → ℝ) (Ω S : Finset G) (hS : S.Nonempty)
    (α b : ℝ) :
    (lowerDil W Ω S α ≤ b ∧ b < upperDil W Ω S hS α) ↔
      (lowerEro W Ω S hS α < ∑ k ∈ Ω, W k - b ∧ ∑ k ∈ Ω, W k - b ≤ upperEro W Ω S α) := by
  rw [lowerEro, upperEro]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

omit [AddCommGroup G] in
/-- **Proposition 4.6, on the bounds, other direction.** -/
theorem activated_ero_iff_activated_dil (W : G → ℝ) (Ω S : Finset G) (hS : S.Nonempty)
    (α b : ℝ) :
    (lowerEro W Ω S hS α ≤ b ∧ b < upperEro W Ω S α) ↔
      (lowerDil W Ω S α < ∑ k ∈ Ω, W k - b ∧ ∑ k ∈ Ω, W k - b ≤ upperDil W Ω S hS α) := by
  rw [lowerEro, upperEro]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

omit [DecidableEq G] in
/-- **Proposition 4.6, on the images.** The thresholded convolution `I ⋆ W > b` is the dilation
on all almost binary images if and only if `I ⋆ W ≥ ∑ W - b` is the erosion on all of them.
No hypothesis on the weights is needed. -/
theorem forall_dilation_iff_forall_erosion {α : ℝ} (hα : 0 < α) (W : G → ℝ) (Ω S : Finset G)
    (b : ℝ) :
    (∀ I : G → ℝ, AlmostBinary α I → dilation (binarize I) S = {x | b < conv I W Ω x}) ↔
      (∀ I : G → ℝ, AlmostBinary α I →
        erosion (binarize I) S = {x | ∑ k ∈ Ω, W k - b ≤ conv I W Ω x}) := by
  refine Iff.trans ?_
    (forall_erosion_iff_forall_dilation hα W Ω S fun c => ∑ k ∈ Ω, W k - b ≤ c).symm
  refine forall₂_congr fun I _ => ?_
  have hset : ({x | b < conv I W Ω x} : Set G) =
      {x | ¬ ∑ k ∈ Ω, W k - b ≤ ∑ k ∈ Ω, W k - conv I W Ω x} := by
    ext x
    change b < conv I W Ω x ↔ ¬ ∑ k ∈ Ω, W k - b ≤ ∑ k ∈ Ω, W k - conv I W Ω x
    rw [not_le]
    constructor <;> intro h <;> linarith
  exact Eq.congr_right hset

/-! ## Proposition 4.7 and Corollary 4.1 -/

/-- **Proposition 4.7.** If `(W, b)` is activated, the thresholded convolution only depends on
the associated binary image. -/
theorem thresholded_conv_eq_of_binarize_eq (op : Op) {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1 / 2)
    (W : G → ℝ) {Ω S : Finset G} (hSΩ : S ⊆ Ω) (hS : S.Nonempty) {b : ℝ}
    (hL : lower op W Ω S hS α ≤ b) (hU : b < upper op W Ω S hS α) {I₁ I₂ : G → ℝ}
    (hI₁ : AlmostBinary α I₁) (hI₂ : AlmostBinary α I₂) (h : binarize I₁ = binarize I₂) :
    {x | b < conv I₁ W Ω x} = {x | b < conv I₂ W Ω x} := by
  have H := (morpho_equiv_strict op hα hα' W hSΩ hS b).2 ⟨hL, hU⟩
  rw [← H I₁ hI₁, ← H I₂ hI₂, h]

omit [DecidableEq G] in
/-- **Corollary 4.1.** The thresholded convolutions `I ↦ (I ⋆ W > b)` and
`I ↦ (I ⋆ W ≥ ∑ W - b)` are dual: applying one to the complemented image `1 - I` gives the
complement of the other. This holds for every image, weights and bias. -/
theorem thresholded_conv_dual (I W : G → ℝ) (Ω : Finset G) (b : ℝ) :
    {x | ∑ k ∈ Ω, W k - b ≤ conv I W Ω x} = {x | b < conv (fun y => 1 - I y) W Ω x}ᶜ := by
  ext x
  change ∑ k ∈ Ω, W k - b ≤ conv I W Ω x ↔ ¬ b < conv (fun y => 1 - I y) W Ω x
  rw [conv_one_sub, not_lt]
  constructor <;> intro h <;> linarith

/-! ## Proposition 4.8: when is there an activated bias -/

omit [AddCommGroup G] in
/-- If the lower bound is below the upper bound for one of the two operators, it is for the
dilation. -/
theorem lowerDil_lt_upperDil_iff (op : Op) (W : G → ℝ) (Ω S : Finset G) (hS : S.Nonempty)
    (α : ℝ) :
    lower op W Ω S hS α < upper op W Ω S hS α ↔ lowerDil W Ω S α < upperDil W Ω S hS α := by
  cases op
  · exact Iff.rfl
  · simp only [lower, upper, lowerEro, upperEro]
    constructor <;> intro h <;> linarith

omit [AddCommGroup G] in
/-- **Proposition 4.8.** There are weights and a bias activated for `(α, S, ⋄)` if and only if
`α > (|S| - 1) / (2 (|S| + 1))`. The inequality is strict. -/
theorem exists_activated_iff (op : Op) {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1 / 2) (Ω : Finset G)
    {S : Finset G} (hS : S.Nonempty) :
    (∃ (W : G → ℝ) (b : ℝ), lower op W Ω S hS α ≤ b ∧ b < upper op W Ω S hS α) ↔
      ((S.card : ℝ) - 1) / (2 * (S.card + 1)) < α := by
  have hcard : (0 : ℝ) < 2 * (S.card + 1) := by positivity
  rw [div_lt_iff₀ hcard]
  constructor
  · rintro ⟨W, b, hL, hU⟩
    have hpos := weights_pos_of_activated op hα hα' hS hL hU
    have hlt := (lowerDil_lt_upperDil_iff op W Ω S hS α).1 (lt_of_le_of_lt hL hU)
    obtain ⟨j, hj, hjmin⟩ := Finset.exists_mem_eq_inf' hS W
    have hWj : 0 < W j := hpos j hj
    have h1 : 0 ≤ ∑ k ∈ Ω \ S, max (W k) 0 := Finset.sum_nonneg fun _ _ => le_max_right _ _
    have hneg := sum_min_zero_nonpos W Ω
    have hcardsum : (S.card : ℝ) * W j ≤ ∑ s ∈ S, max (W s) 0 := by
      have := Finset.card_nsmul_le_sum S (fun s => max (W s) 0) (W j) fun s hs =>
        (hjmin ▸ Finset.inf'_le W hs : W j ≤ W s).trans (le_max_left _ _)
      rwa [nsmul_eq_mul] at this
    have h2 : (1 / 2 - α) * ((S.card : ℝ) * W j) ≤ (1 / 2 - α) * ∑ s ∈ S, max (W s) 0 :=
      mul_le_mul_of_nonneg_left hcardsum (by linarith)
    rw [lowerDil, upperDil, hjmin] at hlt
    have h3 : (1 / 2 - α) * ((S.card : ℝ) * W j) < (1 / 2 + α) * W j := by linarith
    have h4 : ((1 / 2 - α) * (S.card : ℝ)) * W j < (1 / 2 + α) * W j := by
      rw [mul_assoc]
      exact h3
    have h5 := lt_of_mul_lt_mul_right h4 hWj.le
    linarith
  · intro h
    obtain ⟨W, hWS, hWnotS⟩ : ∃ W : G → ℝ, (∀ s ∈ S, W s = 1) ∧ (∀ k, k ∉ S → W k = 0) :=
      ⟨fun k => if k ∈ S then 1 else 0, fun s hs => by simp [hs], fun k hk => by simp [hk]⟩
    have hWout : ∀ k ∈ Ω \ S, W k = 0 := fun k hk => hWnotS k (Finset.mem_sdiff.1 hk).2
    have hWnonneg : ∀ k, 0 ≤ W k := by
      intro k
      by_cases hk : k ∈ S
      · rw [hWS k hk]
        exact zero_le_one
      · exact (hWnotS k hk).ge
    have hL : lowerDil W Ω S α = (1 / 2 - α) * S.card := by
      have e1 : ∑ k ∈ Ω \ S, max (W k) 0 = 0 :=
        Finset.sum_eq_zero fun k hk => by rw [hWout k hk, max_self]
      have e2 : ∑ s ∈ S, max (W s) 0 = S.card := by
        rw [Finset.sum_congr rfl fun s hs => by rw [hWS s hs, max_eq_left zero_le_one]]
        simp
      rw [lowerDil, e1, e2, zero_add]
    have hU : (1 / 2 + α) ≤ upperDil W Ω S hS α := by
      have e1 : ∑ k ∈ Ω, min (W k) 0 = 0 :=
        Finset.sum_eq_zero fun k _ => min_eq_right (hWnonneg k)
      have e2 : (1 : ℝ) ≤ S.inf' hS W := (Finset.le_inf'_iff hS W).2 fun s hs => (hWS s hs).ge
      rw [upperDil, e1, add_zero]
      have := mul_le_mul_of_nonneg_left e2 (by linarith : (0 : ℝ) ≤ 1 / 2 + α)
      linarith
    have hlt : lowerDil W Ω S α < upperDil W Ω S hS α := by
      rw [hL]
      linarith
    have hlt' := (lowerDil_lt_upperDil_iff op W Ω S hS α).2 hlt
    exact ⟨W, lower op W Ω S hS α, le_rfl, hlt'⟩

omit [AddCommGroup G] in
/-- Remark 4.6: for `α = 1/2` (binary images), there is always an activated bias. -/
theorem exists_activated_half (op : Op) (Ω : Finset G) {S : Finset G} (hS : S.Nonempty) :
    ∃ (W : G → ℝ) (b : ℝ),
      lower op W Ω S hS (1 / 2) ≤ b ∧ b < upper op W Ω S hS (1 / 2) := by
  rw [exists_activated_iff op (by norm_num) le_rfl Ω hS,
    div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (S.card + 1))]
  linarith

omit [AddCommGroup G] in
/-- With both inequalities large, as in the definition (4.37) of the activated set, the set is
never empty: zero weights and a zero bias satisfy `L⋄ ≤ b ≤ U⋄`. They are not activated in the
sense of Theorem 4.1, which needs one strict inequality. -/
theorem zero_weights_closed_bounds (op : Op) (Ω S : Finset G) (hS : S.Nonempty) (α : ℝ) :
    lower op (fun _ : G => (0 : ℝ)) Ω S hS α ≤ 0 ∧
      0 ≤ upper op (fun _ : G => (0 : ℝ)) Ω S hS α := by
  cases op <;>
    simp [lower, upper, lowerDil, upperDil, lowerEro, upperEro, Finset.inf'_const]

end Bimonn
