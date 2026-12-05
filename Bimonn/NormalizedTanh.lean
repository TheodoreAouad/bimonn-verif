/-
Copyright (c) 2026 Théodore Aouad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Théodore Aouad
-/
module

public import Bimonn.BiSE
public import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# The normalized hyperbolic tangent

The smooth thresholding function used in the thesis: `ξ(x) = (tanh x + 1) / 2`. It is the
sigmoid of Mathlib evaluated at `2 * x`, which gives all the properties of Definition 4.2.

This file imports a large part of the analysis library of Mathlib: it is kept apart so that
the other files stay light.

## Numbering

Statement numbers are those of the defended manuscript (final PDF, July 2024). The corrected
source of the manuscript (December 2026) inserts one proposition and four remarks in chapter 4:
see the section "Numbering" of the README for the correspondence.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace Bimonn

/-- The normalized hyperbolic tangent, written with the sigmoid: `ξ(x) = sigmoid (2 * x)`. -/
def normalizedTanh : SmoothThreshold where
  toFun x := Real.sigmoid (2 * x)
  mem_Icc' x := ⟨Real.sigmoid_nonneg _, Real.sigmoid_le_one _⟩
  strictMono' := fun x y hxy => Real.sigmoid_strictMono (by linarith)
  tendsto_atTop' :=
    Real.tendsto_sigmoid_atTop.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  binary_odd' x := by
    rw [mul_neg]
    exact Real.sigmoid_neg _

/-- The normalized hyperbolic tangent is `(tanh x + 1) / 2`, as in the manuscript. -/
theorem normalizedTanh_apply (x : ℝ) : normalizedTanh x = (Real.tanh x + 1) / 2 := by
  change Real.sigmoid (2 * x) = (Real.tanh x + 1) / 2
  have hpos : 0 < Real.exp x := Real.exp_pos x
  have hneg : Real.exp (-x) = (Real.exp x)⁻¹ := Real.exp_neg x
  have h2 : Real.exp (-(2 * x)) = (Real.exp x)⁻¹ * (Real.exp x)⁻¹ := by
    rw [← hneg, ← Real.exp_add]
    congr 1
    ring
  rw [Real.sigmoid_def, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, h2, hneg]
  field_simp
  ring

end Bimonn
