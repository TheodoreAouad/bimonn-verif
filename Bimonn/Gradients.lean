/-
Copyright (c) 2026 Théodore Aouad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Théodore Aouad
-/
module

public import Bimonn.DualityHypothesis
public import Bimonn.Reparametrization
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Gradients of the BiSE neuron and the duality hypothesis for gradient descent

Sections 4.2.3 and 4.4 of the manuscript made rigorous: the derivatives of the output of a BiSE
neuron with respect to its bias, its scaling factor and one weight; the loss of the dual
training scenario (the complemented dataset); the relation between the bias gradients of the two
scenarios; and the duality hypothesis for gradient descent: two mirrored runs stay mirrored.

## Numbering

Statement numbers are those of the defended manuscript (final PDF, July 2024). The corrected
source of the manuscript (December 2026) inserts one proposition and four remarks in chapter 4:
see the section "Numbering" of the README for the correspondence.
-/

@[expose] public section

noncomputable section

open Finset

namespace Bimonn

variable {G : Type*} [AddCommGroup G]

/-- With a zero scaling factor the output is the constant 1/2: the gradients with respect to the
weights and to the bias vanish at such a point. -/
theorem bise_zero_scale (ξ : SmoothThreshold) (W : G → ℝ) (Ω : Finset G) (b : ℝ) (I : G → ℝ)
    (x : G) : bise ξ W Ω b 0 I x = 1 / 2 := by
  simp [bise, ξ.apply_zero]

/-- Derivative of the output with respect to the bias: `-p * ξ'`. -/
theorem hasDerivAt_bise_bias (ξ : SmoothThreshold) (W : G → ℝ) (Ω : Finset G) (b p : ℝ)
    (I : G → ℝ) (x : G) {ξ' : ℝ}
    (h : HasDerivAt (fun t => ξ t) ξ' (p * (conv I W Ω x - b))) :
    HasDerivAt (fun b' => bise ξ W Ω b' p I x) (-p * ξ') b := by
  have hin : HasDerivAt (fun b' : ℝ => p * (conv I W Ω x - b')) (-p) b := by
    have := ((hasDerivAt_id' (x := b)).const_sub (conv I W Ω x)).const_mul p
    simpa using this
  exact (h.comp b hin).congr_deriv (by ring)

/-- Derivative of the output with respect to the scaling factor: `(I ⋆ W - b) * ξ'`. -/
theorem hasDerivAt_bise_scale (ξ : SmoothThreshold) (W : G → ℝ) (Ω : Finset G) (b p : ℝ)
    (I : G → ℝ) (x : G) {ξ' : ℝ}
    (h : HasDerivAt (fun t => ξ t) ξ' (p * (conv I W Ω x - b))) :
    HasDerivAt (fun p' => bise ξ W Ω b p' I x) ((conv I W Ω x - b) * ξ') p := by
  have hin : HasDerivAt (fun p' : ℝ => p' * (conv I W Ω x - b)) (conv I W Ω x - b) p :=
    (hasDerivAt_id' (x := p)).mul_const _ |>.congr_deriv (one_mul _)
  exact (h.comp p hin).congr_deriv (by ring)

/-- Derivative of the output with respect to the weight `W j`: `p * I (x - j) * ξ'`. -/
theorem hasDerivAt_bise_weight [DecidableEq G] (ξ : SmoothThreshold) (W : G → ℝ) {Ω : Finset G}
    (b p : ℝ) (I : G → ℝ) (x : G) {j : G} (hj : j ∈ Ω) {ξ' : ℝ}
    (h : HasDerivAt (fun t => ξ t) ξ' (p * (conv I W Ω x - b))) :
    HasDerivAt (fun t => bise ξ (Function.update W j t) Ω b p I x) (p * I (x - j) * ξ')
      (W j) := by
  set c : ℝ := ∑ k ∈ Ω.erase j, I (x - k) * W k with hc
  have hconv : ∀ t : ℝ, conv I (Function.update W j t) Ω x = I (x - j) * t + c := by
    intro t
    unfold conv
    rw [← Finset.add_sum_erase Ω _ hj, Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  have hW : conv I W Ω x = I (x - j) * W j + c := by
    have := hconv (W j)
    rwa [Function.update_eq_self] at this
  have hin : HasDerivAt (fun t : ℝ => p * (I (x - j) * t + c - b)) (p * I (x - j)) (W j) := by
    have := ((((hasDerivAt_id' (x := W j)).const_mul (I (x - j))).add_const c).sub_const b
      ).const_mul p
    simpa using this
  have hval : p * (I (x - j) * W j + c - b) = p * (conv I W Ω x - b) := by rw [hW]
  have h' : HasDerivAt (fun t => ξ t) ξ' (p * (I (x - j) * W j + c - b)) := by
    rw [hval]; exact h
  have := h'.comp (W j) hin
  have hfun : (fun t : ℝ => bise ξ (Function.update W j t) Ω b p I x) =
      (fun t => ξ t) ∘ fun t : ℝ => p * (I (x - j) * t + c - b) := by
    funext t
    simp [bise, hconv]
  rw [hfun]
  simpa [mul_comm] using this

/-- The loss of the BiSE `(W, b)` on a dataset of examples `(I d, T d)`, `d ∈ data`. -/
def datasetLoss {D : Type*} (l : (G → ℝ) → (G → ℝ) → ℝ) (ξ : SmoothThreshold) (Ω : Finset G)
    (p : ℝ) (data : Finset D) (I T : D → G → ℝ) (W : G → ℝ) (b : ℝ) : ℝ :=
  ∑ d ∈ data, l (bise ξ W Ω b p (I d)) (T d)

/-- Dual scenario: with a self-dual loss, the loss of `(W, b)` on the complemented dataset is
the loss of `(W, ∑ W - b)` on the dataset. -/
theorem datasetLoss_dual {D : Type*} {l : (G → ℝ) → (G → ℝ) → ℝ} (hl : SelfDualLoss l)
    (ξ : SmoothThreshold) (Ω : Finset G) (p : ℝ) (data : Finset D) (I T : D → G → ℝ)
    (W : G → ℝ) (b : ℝ) :
    datasetLoss l ξ Ω p data (fun d y => 1 - I d y) (fun d y => 1 - T d y) W b =
      datasetLoss l ξ Ω p data I T W (∑ k ∈ Ω, W k - b) :=
  Finset.sum_congr rfl fun d _ => loss_dual_scenario hl ξ W Ω b p (I d) (T d)

/-- The bias gradient of the dual scenario is the opposite of the bias gradient of the primal
scenario, taken at the mirrored bias `∑ W - b`. -/
theorem deriv_datasetLoss_dual_bias {D : Type*} {l : (G → ℝ) → (G → ℝ) → ℝ}
    (hl : SelfDualLoss l) (ξ : SmoothThreshold) (Ω : Finset G) (p : ℝ) (data : Finset D)
    (I T : D → G → ℝ) (W : G → ℝ) (b : ℝ) :
    deriv (fun b' => datasetLoss l ξ Ω p data (fun d y => 1 - I d y) (fun d y => 1 - T d y) W b')
        b =
      -deriv (fun b' => datasetLoss l ξ Ω p data I T W b') (∑ k ∈ Ω, W k - b) := by
  have hfun : (fun b' => datasetLoss l ξ Ω p data (fun d y => 1 - I d y)
        (fun d y => 1 - T d y) W b') =
      fun b' => datasetLoss l ξ Ω p data I T W (∑ k ∈ Ω, W k - b') :=
    funext fun b' => datasetLoss_dual hl ξ Ω p data I T W b'
  rw [hfun]
  exact deriv_comp_const_sub (f := fun b' => datasetLoss l ξ Ω p data I T W b') (a := ∑ k ∈ Ω, W k)
    (x := b)

/-- At the neutral bias `b = ∑ W / 2`, the two bias gradients are opposite. -/
theorem deriv_datasetLoss_dual_bias_half {D : Type*} {l : (G → ℝ) → (G → ℝ) → ℝ}
    (hl : SelfDualLoss l) (ξ : SmoothThreshold) (Ω : Finset G) (p : ℝ) (data : Finset D)
    (I T : D → G → ℝ) (W : G → ℝ) :
    deriv (fun b' => datasetLoss l ξ Ω p data (fun d y => 1 - I d y) (fun d y => 1 - T d y) W b')
        ((∑ k ∈ Ω, W k) / 2) =
      -deriv (fun b' => datasetLoss l ξ Ω p data I T W b') ((∑ k ∈ Ω, W k) / 2) := by
  rw [deriv_datasetLoss_dual_bias hl ξ Ω p data I T W]
  congr 2
  ring

/-- Dual BiSE: on the complemented dataset, the loss of `(W, b)` is the loss of `(W, K - b)`. The
mirrored bias no longer depends on the weights. -/
theorem datasetLoss_dual_normalized {D : Type*} {l : (G → ℝ) → (G → ℝ) → ℝ}
    (hl : SelfDualLoss l) (ξ : SmoothThreshold) (Ω : Finset G) (p K : ℝ) (data : Finset D)
    (I T : D → G → ℝ) (W : G → ℝ) (b : ℝ) (h : ∑ j ∈ Ω, W j ≠ 0) :
    datasetLoss l ξ Ω p data (fun d y => 1 - I d y) (fun d y => 1 - T d y)
        (normalizeWeights K W Ω) b =
      datasetLoss l ξ Ω p data I T (normalizeWeights K W Ω) (K - b) := by
  rw [datasetLoss_dual hl, sum_normalizeWeights K W Ω h]

/-- One step of gradient descent on the pair (weights, bias), with step `η` and gradient fields
`gW` (for the weights) and `gb` (for the bias). -/
def gdStep {ι : Type*} (η : ℝ) (gW : (ι → ℝ) × ℝ → ι → ℝ) (gb : (ι → ℝ) × ℝ → ℝ)
    (θ : (ι → ℝ) × ℝ) : (ι → ℝ) × ℝ :=
  (fun k => θ.1 k - η * gW θ k, θ.2 - η * gb θ)

/-- Duality hypothesis for gradient descent: if the gradient fields of the dual scenario are the
mirror of those of the primal scenario (same on the weights, opposite on the bias, at the
mirrored point `(W, K - b)`), two runs started at mirrored points stay mirrored forever. -/
theorem gd_mirror {ι : Type*} (K η : ℝ) (gW₁ gW₂ : (ι → ℝ) × ℝ → ι → ℝ)
    (gb₁ gb₂ : (ι → ℝ) × ℝ → ℝ) (hW : ∀ W b, gW₂ (W, b) = gW₁ (W, K - b))
    (hb : ∀ W b, gb₂ (W, b) = -gb₁ (W, K - b)) (θ₁ θ₂ : (ι → ℝ) × ℝ)
    (h0 : θ₁ = (θ₂.1, K - θ₂.2)) (t : ℕ) :
    (gdStep η gW₁ gb₁)^[t] θ₁ =
      (((gdStep η gW₂ gb₂)^[t] θ₂).1, K - ((gdStep η gW₂ gb₂)^[t] θ₂).2) := by
  induction t with
  | zero => simpa using h0
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    set φ := (gdStep η gW₂ gb₂)^[n] θ₂ with hφ
    obtain ⟨W, b⟩ := φ
    simp only [gdStep, hW, hb]
    refine Prod.ext ?_ ?_
    · rfl
    · ring

/-- Same weights and bias `K / 2` at the start: the weights of the two runs stay equal and the
two biases keep summing to `K`. -/
theorem gd_mirror_half {ι : Type*} (K η : ℝ) (gW₁ gW₂ : (ι → ℝ) × ℝ → ι → ℝ)
    (gb₁ gb₂ : (ι → ℝ) × ℝ → ℝ) (hW : ∀ W b, gW₂ (W, b) = gW₁ (W, K - b))
    (hb : ∀ W b, gb₂ (W, b) = -gb₁ (W, K - b)) (W₀ : ι → ℝ) (t : ℕ) :
    ((gdStep η gW₁ gb₁)^[t] (W₀, K / 2)).1 = ((gdStep η gW₂ gb₂)^[t] (W₀, K / 2)).1 ∧
      ((gdStep η gW₁ gb₁)^[t] (W₀, K / 2)).2 + ((gdStep η gW₂ gb₂)^[t] (W₀, K / 2)).2 = K := by
  have h := gd_mirror K η gW₁ gW₂ gb₁ gb₂ hW hb (W₀, K / 2) (W₀, K / 2)
    (by simp only [Prod.mk.injEq, true_and]; ring) t
  rw [h]
  exact ⟨rfl, by ring⟩

/-- Dual BiSE: the directional derivatives in the weights of the two scenarios agree (at the
mirrored bias). -/
theorem deriv_datasetLoss_dual_normalized_weights {D : Type*} {l : (G → ℝ) → (G → ℝ) → ℝ}
    (hl : SelfDualLoss l) (ξ : SmoothThreshold) (Ω : Finset G) (p K : ℝ) (data : Finset D)
    (I T : D → G → ℝ) (W v : G → ℝ) (b : ℝ) (h : ∑ j ∈ Ω, W j ≠ 0) :
    deriv (fun t : ℝ => datasetLoss l ξ Ω p data (fun d y => 1 - I d y) (fun d y => 1 - T d y)
        (normalizeWeights K (fun k => W k + t * v k) Ω) b) 0 =
      deriv (fun t : ℝ => datasetLoss l ξ Ω p data I T
        (normalizeWeights K (fun k => W k + t * v k) Ω) (K - b)) 0 := by
  have hcont : Continuous fun t : ℝ => ∑ j ∈ Ω, (W j + t * v j) := by fun_prop
  have hne : ∀ᶠ t in nhds (0 : ℝ), ∑ j ∈ Ω, (W j + t * v j) ≠ 0 := by
    refine hcont.continuousAt.eventually_ne ?_
    simpa using h
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [hne] with t ht
  exact datasetLoss_dual_normalized hl ξ Ω p K data I T _ b ht

end Bimonn
