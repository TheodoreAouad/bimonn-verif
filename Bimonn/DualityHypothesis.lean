/-
Copyright (c) 2026 Théodore Aouad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Théodore Aouad
-/
module

public import Bimonn.BiSE
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# BiSE duality and training

Section 4.2.3 of the manuscript: self-dual losses (Definition 4.6) with their two examples
(mean squared error and binary cross-entropy), the fact that the derivative of a smooth
thresholding function is even, and the identity between the loss of the dual scenario and the
loss of the primal scenario with the bias `∑ W - b`.

The gradient computations of the manuscript are not formalized here: only the algebraic
identities they rest on.

## Numbering

Statement numbers are those of the defended manuscript (final PDF, July 2024). The corrected
source of the manuscript (December 2026) inserts one proposition and four remarks in chapter 4:
see the section "Numbering" of the README for the correspondence.
-/

@[expose] public section

noncomputable section

open Finset

namespace Bimonn

/-- A self-dual loss (Definition 4.6): `l (1 - x) (1 - y) = l x y`. -/
def SelfDualLoss {ι : Type*} (l : (ι → ℝ) → (ι → ℝ) → ℝ) : Prop :=
  ∀ x y, l (fun i => 1 - x i) (fun i => 1 - y i) = l x y

/-- The mean squared error. -/
def mseLoss {ι : Type*} [Fintype ι] (x y : ι → ℝ) : ℝ := 1 / 2 * ∑ i, (x i - y i) ^ 2

/-- The binary cross-entropy. -/
def bceLoss {ι : Type*} [Fintype ι] (x y : ι → ℝ) : ℝ :=
  -∑ i, (y i * Real.log (x i) + (1 - y i) * Real.log (1 - x i))

/-- The mean squared error is self-dual. -/
theorem selfDualLoss_mse {ι : Type*} [Fintype ι] : SelfDualLoss (mseLoss (ι := ι)) := by
  intro x y
  unfold mseLoss
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- The binary cross-entropy is self-dual. -/
theorem selfDualLoss_bce {ι : Type*} [Fintype ι] : SelfDualLoss (bceLoss (ι := ι)) := by
  intro x y
  unfold bceLoss
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [sub_sub_cancel]
  ring

/-- The derivative of a smooth thresholding function is even. -/
theorem SmoothThreshold.deriv_neg (ξ : SmoothThreshold) (x : ℝ) :
    deriv (fun t => ξ t) (-x) = deriv (fun t => ξ t) x := by
  have hfun : (fun t => ξ (-t)) = fun t => 1 - ξ t := funext fun t => ξ.binary_odd t
  have h1 := deriv_comp_neg (fun t => ξ t) x
  have h2 : deriv (fun t => ξ (-t)) x = -deriv (fun t => ξ t) x := by
    rw [hfun]
    exact deriv_const_sub (f := fun t => ξ t) (x := x) 1
  rw [h2] at h1
  linarith

/-- For a self-dual loss, the loss of the neuron `(W, b)` on the complemented example
`(1 - I, 1 - T)` is the loss of the neuron `(W, ∑ W - b)` on the example `(I, T)`. -/
theorem loss_dual_scenario {G : Type*} [AddCommGroup G] {l : (G → ℝ) → (G → ℝ) → ℝ}
    (hl : SelfDualLoss l) (ξ : SmoothThreshold) (W : G → ℝ) (Ω : Finset G) (b p : ℝ)
    (I T : G → ℝ) :
    l (bise ξ W Ω b p fun y => 1 - I y) (fun y => 1 - T y) =
      l (bise ξ W Ω (∑ k ∈ Ω, W k - b) p I) T := by
  have h : bise ξ W Ω b p (fun y => 1 - I y) =
      fun x => 1 - bise ξ W Ω (∑ k ∈ Ω, W k - b) p I x := funext fun x => bise_one_sub ξ
  rw [h]
  exact hl _ _

end Bimonn
