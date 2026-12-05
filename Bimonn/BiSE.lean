/-
Copyright (c) 2026 Théodore Aouad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Théodore Aouad
-/
module

public import Bimonn.Equivalence
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# The BiSE neuron

Section 4.2 of the manuscript: smooth thresholding functions (Definition 4.2), the Binary
Structuring Element neuron (Definition 4.3) and its almost binary output (Corollary 4.2).

## Main results

* `binarize_bise`: for `p > 0` and `L⋄ ≤ b < U⋄`, thresholding the output of the neuron at
  `1/2` gives the morphological operator applied to the thresholded input.
* `binarize_bise_of_neg`: for `p < 0` and `L⋄ < b ≤ U⋄`, it gives the complement.
* `almostBinary_bise`: for `p ≠ 0` and `L⋄ < b < U⋄`, the output is almost binary, with the
  explicit parameter `outputParam`.
* `bise_one_sub`: Proposition 4.9 (BiSE duality).

## Modelling notes

* "Increasing" in Definition 4.2 means strictly increasing (the weak notion is called
  non-decreasing): with a threshold function that is flat around `0`, Corollary 4.2 fails.
* Almost everywhere differentiability is not part of the structure: no statement here needs it.
* The reparametrization functions are left out: `W` and `b` stand for `𝒲(θ)` and `ℬ(β)`.

## Numbering

Statement numbers are those of the defended manuscript (final PDF, July 2024). The corrected
source of the manuscript (December 2026) inserts one proposition and four remarks in chapter 4:
see the section "Numbering" of the README for the correspondence.
-/

@[expose] public section

noncomputable section

open Finset Filter Topology

namespace Bimonn

/-! ## Smooth thresholding functions -/

/-- A smooth thresholding function (Definition 4.2): a function `ξ : ℝ → [0, 1]`, strictly
increasing, with limit `1` at `+∞`, and binary-odd: `ξ (-x) = 1 - ξ x`. -/
structure SmoothThreshold where
  /-- The underlying function. -/
  toFun : ℝ → ℝ
  mem_Icc' : ∀ x, 0 ≤ toFun x ∧ toFun x ≤ 1
  strictMono' : StrictMono toFun
  tendsto_atTop' : Tendsto toFun atTop (𝓝 1)
  binary_odd' : ∀ x, toFun (-x) = 1 - toFun x

namespace SmoothThreshold

instance : CoeFun SmoothThreshold fun _ => ℝ → ℝ :=
  ⟨SmoothThreshold.toFun⟩

variable (ξ : SmoothThreshold)

theorem nonneg (x : ℝ) : 0 ≤ ξ x :=
  (ξ.mem_Icc' x).1

theorem le_one (x : ℝ) : ξ x ≤ 1 :=
  (ξ.mem_Icc' x).2

theorem strictMono : StrictMono ξ :=
  ξ.strictMono'

theorem monotone : Monotone ξ :=
  ξ.strictMono'.monotone

theorem tendsto_atTop : Tendsto ξ atTop (𝓝 1) :=
  ξ.tendsto_atTop'

/-- The binary-odd property. -/
theorem binary_odd (x : ℝ) : ξ (-x) = 1 - ξ x :=
  ξ.binary_odd' x

/-- A smooth thresholding function takes the value `1/2` at `0`. -/
theorem apply_zero : ξ 0 = 1 / 2 := by
  have h := ξ.binary_odd 0
  rw [neg_zero] at h
  linarith

theorem half_lt_iff {x : ℝ} : 1 / 2 < ξ x ↔ 0 < x := by
  rw [← ξ.apply_zero]
  exact ξ.strictMono.lt_iff_lt

theorem lt_half_iff {x : ℝ} : ξ x < 1 / 2 ↔ x < 0 := by
  rw [← ξ.apply_zero]
  exact ξ.strictMono.lt_iff_lt

theorem abs_half_sub_of_neg {x : ℝ} (hx : x < 0) : |1 / 2 - ξ x| = 1 / 2 - ξ x :=
  abs_of_pos (by linarith [ξ.lt_half_iff.2 hx])

theorem abs_half_sub_of_pos {x : ℝ} (hx : 0 < x) : |1 / 2 - ξ x| = ξ x - 1 / 2 := by
  rw [abs_of_neg (by linarith [ξ.half_lt_iff.2 hx])]
  ring

end SmoothThreshold

/-! ## The neuron -/

variable {G : Type*} [AddCommGroup G]

/-- The BiSE neuron (Definition 4.3): `χ(I) = ξ (p * (I ⋆ W - b))`, where `W` are the
(reparametrized) weights, `b` the (reparametrized) bias and `p` the scaling factor. -/
def bise (ξ : SmoothThreshold) (W : G → ℝ) (Ω : Finset G) (b p : ℝ) (I : G → ℝ) (x : G) : ℝ :=
  ξ (p * (conv I W Ω x - b))

/-- The almost binary parameter of the output of an activated neuron (equation (4.126)):
`α₂ = min_{F ∈ {L, U}} |1/2 - ξ (|p| * (F - b))|`. -/
def outputParam (ξ : SmoothThreshold) (p L U b : ℝ) : ℝ :=
  min |1 / 2 - ξ (|p| * (L - b))| |1 / 2 - ξ (|p| * (U - b))|

variable (ξ : SmoothThreshold) {W : G → ℝ} {Ω : Finset G} {b p : ℝ} {I : G → ℝ} {x : G}

/-- The output of the neuron lies in `[0, 1]`. -/
theorem bise_mem_Icc : 0 ≤ bise ξ W Ω b p I x ∧ bise ξ W Ω b p I x ≤ 1 :=
  ⟨ξ.nonneg _, ξ.le_one _⟩

/-- For `p > 0`, the output is above `1/2` exactly where the convolution is above the bias. -/
theorem half_lt_bise_iff (hp : 0 < p) : 1 / 2 < bise ξ W Ω b p I x ↔ b < conv I W Ω x := by
  rw [bise, ξ.half_lt_iff, mul_pos_iff_of_pos_left hp, sub_pos]

/-- For `p < 0`, the output is above `1/2` exactly where the convolution is below the bias. -/
theorem half_lt_bise_iff_of_neg (hp : p < 0) :
    1 / 2 < bise ξ W Ω b p I x ↔ conv I W Ω x < b := by
  rw [bise, ξ.half_lt_iff]
  constructor
  · intro h
    by_contra hcon
    have : p * (conv I W Ω x - b) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hp.le (by linarith)
    linarith
  · intro h
    exact mul_pos_of_neg_of_neg hp (by linarith)

/-- Changing the sign of the scaling factor complements the output. -/
theorem bise_neg_scale : bise ξ W Ω b (-p) I x = 1 - bise ξ W Ω b p I x := by
  rw [bise, bise, neg_mul, ξ.binary_odd]

/-- **Proposition 4.9 (BiSE duality).** The neuron of parameters `(W, b)` applied to the
complemented image `1 - I` is the complement of the neuron of parameters `(W, ∑ W - b)`
applied to `I`. -/
theorem bise_one_sub :
    bise ξ W Ω b p (fun y => 1 - I y) x = 1 - bise ξ W Ω (∑ k ∈ Ω, W k - b) p I x := by
  rw [bise, bise, conv_one_sub, ← ξ.binary_odd]
  congr 1
  ring

/-! ## Corollary 4.2: an activated neuron is a morphological operator -/

section Activated

variable [DecidableEq G] {α : ℝ} {S : Finset G}

/-- **Corollary 4.2, commutation with the threshold, `p > 0`.** If `L⋄ ≤ b < U⋄`, then
`(χ(I) > 1/2) = (I > 1/2) ⋄ S` for every almost binary image `I` of parameter `α`. -/
theorem binarize_bise (op : Op) (hα : 0 < α) (hSΩ : S ⊆ Ω) (hS : S.Nonempty)
    (hL : lower op W Ω S hS α ≤ b) (hU : b < upper op W Ω S hS α) (hp : 0 < p)
    (hI : AlmostBinary α I) :
    binarize (bise ξ W Ω b p I) = op.apply (binarize I) S := by
  ext x
  rw [mem_binarize, half_lt_bise_iff ξ hp]
  constructor
  · intro hx
    by_contra hcon
    have := conv_le_lower op hα hSΩ hS hI hcon (W := W)
    linarith
  · intro hx
    exact lt_of_lt_of_le hU (upper_le_conv op hα hSΩ hS hI hx)

/-- **Corollary 4.2, commutation with the threshold, `p < 0`.** If `L⋄ < b ≤ U⋄`, then
`(χ(I) > 1/2)` is the complement of `(I > 1/2) ⋄ S`. -/
theorem binarize_bise_of_neg (op : Op) (hα : 0 < α) (hSΩ : S ⊆ Ω) (hS : S.Nonempty)
    (hL : lower op W Ω S hS α < b) (hU : b ≤ upper op W Ω S hS α) (hp : p < 0)
    (hI : AlmostBinary α I) :
    binarize (bise ξ W Ω b p I) = (op.apply (binarize I) S)ᶜ := by
  ext x
  rw [mem_binarize, half_lt_bise_iff_of_neg ξ hp, Set.mem_compl_iff]
  constructor
  · intro hx hmem
    have := upper_le_conv op hα hSΩ hS hI hmem (W := W)
    linarith
  · intro hx
    exact lt_of_le_of_lt (conv_le_lower op hα hSΩ hS hI hx) hL

omit [AddCommGroup G] [DecidableEq G] in
/-- The output parameter is positive when the bias is strictly between the two bounds. -/
theorem outputParam_pos {L U : ℝ} (hL : L < b) (hU : b < U) (hp : p ≠ 0) :
    0 < outputParam ξ p L U b := by
  have hp' : 0 < |p| := abs_pos.2 hp
  have h1 : |p| * (L - b) < 0 := mul_neg_of_pos_of_neg hp' (by linarith)
  have h2 : 0 < |p| * (U - b) := mul_pos hp' (by linarith)
  rw [outputParam, ξ.abs_half_sub_of_neg h1, ξ.abs_half_sub_of_pos h2]
  exact lt_min (by linarith [ξ.lt_half_iff.2 h1]) (by linarith [ξ.half_lt_iff.2 h2])

omit [AddCommGroup G] [DecidableEq G] in
/-- At the boundary `b = L`, the output parameter is `0`: the output is no longer almost
binary. This is why Corollary 4.2 needs the strict inequalities `L < b < U`. -/
theorem outputParam_self_lower (p L U : ℝ) : outputParam ξ p L U L = 0 := by
  rw [outputParam, sub_self, mul_zero, ξ.apply_zero, sub_self, abs_zero]
  exact min_eq_left (abs_nonneg _)

omit [AddCommGroup G] [DecidableEq G] in
/-- The output parameter is at most `1/2`. -/
theorem outputParam_le_half (p L U b : ℝ) : outputParam ξ p L U b ≤ 1 / 2 := by
  refine (min_le_left _ _).trans (abs_le.2 ⟨?_, ?_⟩)
  · linarith [ξ.le_one (|p| * (L - b))]
  · linarith [ξ.nonneg (|p| * (L - b))]

/-- Almost binary output for a positive scaling factor. -/
theorem almostBinary_bise_of_pos (op : Op) (hα : 0 < α) (hSΩ : S ⊆ Ω) (hS : S.Nonempty)
    (hL : lower op W Ω S hS α < b) (hU : b < upper op W Ω S hS α) (hp : 0 < p)
    (hI : AlmostBinary α I) :
    AlmostBinary (outputParam ξ p (lower op W Ω S hS α) (upper op W Ω S hS α) b)
      (bise ξ W Ω b p I) := by
  have h1 : p * (lower op W Ω S hS α - b) < 0 := mul_neg_of_pos_of_neg hp (by linarith)
  have h2 : 0 < p * (upper op W Ω S hS α - b) := mul_pos hp (by linarith)
  intro x
  rw [outputParam, abs_of_pos hp, ξ.abs_half_sub_of_neg h1, ξ.abs_half_sub_of_pos h2]
  by_cases hx : x ∈ op.apply (binarize I) S
  · right
    refine ⟨?_, ξ.le_one _⟩
    have hconv := upper_le_conv op hα hSΩ hS hI hx (W := W)
    have hmono : ξ (p * (upper op W Ω S hS α - b)) ≤ bise ξ W Ω b p I x :=
      ξ.monotone (mul_le_mul_of_nonneg_left (by linarith) hp.le)
    have := min_le_right (1 / 2 - ξ (p * (lower op W Ω S hS α - b)))
      (ξ (p * (upper op W Ω S hS α - b)) - 1 / 2)
    linarith
  · left
    refine ⟨ξ.nonneg _, ?_⟩
    have hconv := conv_le_lower op hα hSΩ hS hI hx (W := W)
    have hmono : bise ξ W Ω b p I x ≤ ξ (p * (lower op W Ω S hS α - b)) :=
      ξ.monotone (mul_le_mul_of_nonneg_left (by linarith) hp.le)
    have := min_le_left (1 / 2 - ξ (p * (lower op W Ω S hS α - b)))
      (ξ (p * (upper op W Ω S hS α - b)) - 1 / 2)
    linarith

/-- **Corollary 4.2, almost binary output.** If `L⋄ < b < U⋄` and `p ≠ 0`, the neuron sends
the almost binary images of parameter `α` to almost binary images of parameter
`α₂ = outputParam ξ p L⋄ U⋄ b`. -/
theorem almostBinary_bise (op : Op) (hα : 0 < α) (hSΩ : S ⊆ Ω) (hS : S.Nonempty)
    (hL : lower op W Ω S hS α < b) (hU : b < upper op W Ω S hS α) (hp : p ≠ 0)
    (hI : AlmostBinary α I) :
    AlmostBinary (outputParam ξ p (lower op W Ω S hS α) (upper op W Ω S hS α) b)
      (bise ξ W Ω b p I) := by
  rcases lt_or_gt_of_ne hp with hneg | hpos
  · have h := almostBinary_bise_of_pos ξ op hα hSΩ hS hL hU (neg_pos.2 hneg) hI
    have hfun : bise ξ W Ω b p I = fun x => 1 - bise ξ W Ω b (-p) I x := by
      funext x
      rw [bise_neg_scale]
      ring
    have hparam : outputParam ξ p (lower op W Ω S hS α) (upper op W Ω S hS α) b =
        outputParam ξ (-p) (lower op W Ω S hS α) (upper op W Ω S hS α) b := by
      rw [outputParam, outputParam, abs_neg]
    rw [hfun, hparam]
    exact h.one_sub
  · exact almostBinary_bise_of_pos ξ op hα hSΩ hS hL hU hpos hI

end Activated

end Bimonn
