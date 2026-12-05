/-
Copyright (c) 2026 Théodore Aouad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Théodore Aouad
-/
module

public import Bimonn.NormalizedTanh
public import Mathlib.Probability.StrongLaw
public import Mathlib.Analysis.Calculus.Deriv.CompMul
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Initialization of the BiSE neuron

Section 4.5 of the manuscript (initialization). The section is a heuristic derivation under
probabilistic assumptions and a piecewise linear approximation of the threshold. What is
formalized here is what is exact: the algebra of the chosen mean and variance, the range of the
output, the expectation `1/2` of the output for a symmetric law, and the limit behind the dual
initialization (strong law of large numbers). The variance recurrence itself (appendix) is not
formalized.

## Numbering

Statement numbers are those of the defended manuscript (final PDF, July 2024). The corrected
source of the manuscript (December 2026) inserts one proposition and four remarks in chapter 4:
see the section "Numbering" of the README for the correspondence.
-/

@[expose] public section

noncomputable section

open Finset Filter Topology

namespace Bimonn

/-! ## Mean and variance of the weights -/

/-- The mean chosen for the weights: `μ = (√3 + 2) / (4 p' √n)`. -/
def initMean (p' n : ℝ) : ℝ := (Real.sqrt 3 + 2) / (4 * p' * Real.sqrt n)

/-- The variance given by the constraint `p'² n (σ + μ²) = 1`. -/
def initVar (p' n : ℝ) : ℝ := 1 / (p' ^ 2 * n) - initMean p' n ^ 2

/-- The constraint `p'² n (σ + μ²) = 1` holds for the chosen variance. -/
theorem initVar_constraint {p' n : ℝ} (hp : p' ≠ 0) (hn : n ≠ 0) :
    p' ^ 2 * n * (initVar p' n + initMean p' n ^ 2) = 1 := by
  unfold initVar
  rw [sub_add_cancel]
  field_simp

/-- Equation (ub-mean): the variance is positive iff the mean is below `1 / (p' √n)`. -/
theorem var_pos_iff {p' n μ : ℝ} (hp : 0 < p') (hn : 0 < n) (hμ : 0 < μ) :
    0 < 1 / (p' ^ 2 * n) - μ ^ 2 ↔ μ < 1 / (p' * Real.sqrt n) := by
  have hs : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn.le
  have hpos : 0 < p' * Real.sqrt n := mul_pos hp (Real.sqrt_pos.2 hn)
  have h1 : 1 / (p' ^ 2 * n) = (1 / (p' * Real.sqrt n)) ^ 2 := by
    rw [div_pow, mul_pow, hs, one_pow]
  rw [h1, sub_pos]
  exact sq_lt_sq₀ hμ.le (by positivity)

/-- Equation (lb-mean): the uniform law has positive values iff the mean is above
`√3 / (2 p' √n)`. -/
theorem three_var_lt_sq_iff {p' n μ : ℝ} (hp : 0 < p') (hn : 0 < n) (hμ : 0 < μ) :
    3 * (1 / (p' ^ 2 * n) - μ ^ 2) < μ ^ 2 ↔ Real.sqrt 3 / (2 * p' * Real.sqrt n) < μ := by
  have hs : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn.le
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < p' * Real.sqrt n := mul_pos hp (Real.sqrt_pos.2 hn)
  have h1 : 3 * (1 / (p' ^ 2 * n) - μ ^ 2) + μ ^ 2 - μ ^ 2 =
      3 * (1 / (p' ^ 2 * n)) - 3 * μ ^ 2 := by ring
  have h2 : 3 * (1 / (p' ^ 2 * n) - μ ^ 2) < μ ^ 2 ↔
      (Real.sqrt 3 / (p' * Real.sqrt n)) ^ 2 < (2 * μ) ^ 2 := by
    rw [div_pow, mul_pow, mul_pow, hs, h3]
    constructor
    · intro h
      have : 3 / (p' ^ 2 * n) = 3 * (1 / (p' ^ 2 * n)) := by ring
      nlinarith
    · intro h
      have : 3 / (p' ^ 2 * n) = 3 * (1 / (p' ^ 2 * n)) := by ring
      nlinarith
  rw [h2, sq_lt_sq₀ (by positivity) (by positivity)]
  have h4 : Real.sqrt 3 / (2 * p' * Real.sqrt n) = (Real.sqrt 3 / (p' * Real.sqrt n)) / 2 := by
    field_simp
  rw [h4]
  constructor <;> intro h <;> linarith

/-- The numerical facts on `√3` used below. -/
theorem sqrt_three_bounds : 5 / 4 < Real.sqrt 3 ∧ Real.sqrt 3 < 2 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  constructor <;> nlinarith

/-- The chosen mean lies strictly between the two bounds (it is their midpoint). -/
theorem initMean_bounds {p' n : ℝ} (hp : 0 < p') (hn : 0 < n) :
    Real.sqrt 3 / (2 * p' * Real.sqrt n) < initMean p' n ∧
      initMean p' n < 1 / (p' * Real.sqrt n) := by
  have hq : 0 < p' * Real.sqrt n := mul_pos hp (Real.sqrt_pos.2 hn)
  obtain ⟨h1, h2⟩ := sqrt_three_bounds
  have e1 : Real.sqrt 3 / (2 * p' * Real.sqrt n) =
      (2 * Real.sqrt 3) / (4 * (p' * Real.sqrt n)) := by
    field_simp; ring
  have e2 : initMean p' n = (Real.sqrt 3 + 2) / (4 * (p' * Real.sqrt n)) := by
    unfold initMean; rw [mul_assoc]
  have e3 : 1 / (p' * Real.sqrt n) = 4 / (4 * (p' * Real.sqrt n)) := by
    field_simp
  rw [e1, e2, e3]
  constructor
  · exact div_lt_div_of_pos_right (by linarith) (by positivity)
  · exact div_lt_div_of_pos_right (by linarith) (by positivity)

/-- The chosen mean is the midpoint of the two bounds. -/
theorem initMean_eq_midpoint {p' n : ℝ} (hp : 0 < p') (hn : 0 < n) :
    initMean p' n = (Real.sqrt 3 / (2 * p' * Real.sqrt n) + 1 / (p' * Real.sqrt n)) / 2 := by
  have hq : 0 < p' * Real.sqrt n := mul_pos hp (Real.sqrt_pos.2 hn)
  unfold initMean
  field_simp
  ring

/-- The chosen mean is positive. -/
theorem initMean_pos {p' n : ℝ} (hp : 0 < p') (hn : 0 < n) : 0 < initMean p' n := by
  have h0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have := Real.sqrt_pos.2 hn
  unfold initMean
  positivity

/-- The chosen variance is positive. -/
theorem initVar_pos {p' n : ℝ} (hp : 0 < p') (hn : 0 < n) : 0 < initVar p' n :=
  (var_pos_iff hp hn (initMean_pos hp hn)).2 (initMean_bounds hp hn).2

/-- The lower end `μ - √(3σ)` of the uniform law is positive: the initial weights are
positive. -/
theorem sqrt_three_initVar_lt {p' n : ℝ} (hp : 0 < p') (hn : 0 < n) :
    Real.sqrt (3 * initVar p' n) < initMean p' n := by
  have hμ := initMean_pos hp hn
  have h := (three_var_lt_sq_iff hp hn hμ).2 (initMean_bounds hp hn).1
  rw [Real.sqrt_lt' hμ]
  exact h

/-- The uniform law on `[μ - √(3σ), μ + √(3σ)]` has midpoint `μ`. -/
theorem uniform_midpoint (μ σ : ℝ) :
    ((μ - Real.sqrt (3 * σ)) + (μ + Real.sqrt (3 * σ))) / 2 = μ := by
  ring

/-- And its variance `(b - a)² / 12` is `σ`. -/
theorem uniform_variance (μ : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) :
    ((μ + Real.sqrt (3 * σ)) - (μ - Real.sqrt (3 * σ))) ^ 2 / 12 = σ := by
  have h : Real.sqrt (3 * σ) ^ 2 = 3 * σ := Real.sq_sqrt (by positivity)
  nlinarith

/-! ## The scaling factor -/

/-- The tangent chosen in the summary: `p' = (√3 + 2) / (8 c) * √n`, with `c = ξ⁻¹(h)`. -/
def initScale (c n : ℝ) : ℝ := (Real.sqrt 3 + 2) / (8 * c) * Real.sqrt n

/-- With the chosen tangent, the mean of the weights is `2 c / n`. -/
theorem initMean_initScale {c n : ℝ} (hc : 0 < c) (hn : 0 < n) :
    initMean (initScale c n) n = 2 * c / n := by
  have hs : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn.le
  have hq := Real.sqrt_pos.2 hn
  have h0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  unfold initMean initScale
  have : 0 < Real.sqrt 3 + 2 := by linarith
  generalize Real.sqrt n = s at hs hq ⊢
  subst hs
  field_simp
  ring

/-- With this choice the sum of the weights is about `K = μ n = 2 ξ⁻¹(h)`. -/
theorem initMean_initScale_mul {c n : ℝ} (hc : 0 < c) (hn : 0 < n) :
    initMean (initScale c n) n * n = 2 * c := by
  rw [initMean_initScale hc hn]
  field_simp

/-- The output reaches the level `h = ξ c` on a full image iff `p' ≤ initScale c n`
(with the bias `b = μ n / 2`). -/
theorem le_apply_half_sum_iff (ξ : SmoothThreshold) {c p' n : ℝ} (hc : 0 < c) (hp : 0 < p')
    (hn : 0 < n) : ξ c ≤ ξ (initMean p' n * n / 2) ↔ p' ≤ initScale c n := by
  rw [ξ.strictMono.le_iff_le]
  have hs : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn.le
  have hq := Real.sqrt_pos.2 hn
  have h0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have e : initMean p' n * n / 2 = (Real.sqrt 3 + 2) * Real.sqrt n / (8 * p') := by
    unfold initMean
    generalize Real.sqrt n = s at hs hq ⊢
    subst hs
    field_simp
    ring
  rw [e]
  unfold initScale
  have h8 : 0 < 8 * p' := by positivity
  have h9 : 0 < Real.sqrt 3 + 2 := by linarith
  rw [le_div_iff₀ h8]
  have e2 : (Real.sqrt 3 + 2) / (8 * c) * Real.sqrt n =
      (Real.sqrt 3 + 2) * Real.sqrt n / (8 * c) := by ring
  rw [e2, le_div_iff₀ (by positivity)]
  constructor <;> intro h <;> nlinarith

/-! ## The output on constant images -/

variable {G : Type*} [AddCommGroup G]

/-- With the bias `∑ W / 2`, the output on the image full of ones is `ξ (p * ∑ W / 2)`. -/
theorem bise_one_half_sum (ξ : SmoothThreshold) (W : G → ℝ) (Ω : Finset G) (p : ℝ) (x : G) :
    bise ξ W Ω ((∑ k ∈ Ω, W k) / 2) p (fun _ => 1) x = ξ (p * ((∑ k ∈ Ω, W k) / 2)) := by
  unfold bise conv
  simp only [one_mul]
  congr 2
  ring

/-- And on the image full of zeros it is the complement. -/
theorem bise_zero_half_sum (ξ : SmoothThreshold) (W : G → ℝ) (Ω : Finset G) (p : ℝ) (x : G) :
    bise ξ W Ω ((∑ k ∈ Ω, W k) / 2) p (fun _ => 0) x = 1 - ξ (p * ((∑ k ∈ Ω, W k) / 2)) := by
  unfold bise conv
  simp only [zero_mul, Finset.sum_const_zero, zero_sub, mul_neg]
  exact ξ.binary_odd _

omit [AddCommGroup G] in
/-- `p' = p * ξ'(0)`: the tangent at `0` of `x ↦ ξ (p x)`. -/
theorem deriv_comp_scale (ξ : SmoothThreshold) (p : ℝ) :
    deriv (fun x => ξ (p * x)) 0 = p * deriv (fun t => ξ t) 0 := by
  have := deriv_comp_mul_left p (fun t => ξ t) (0 : ℝ)
  simpa using this

/-! ## The dual initialization -/

/-- Arithmetic of the dual initialization: mean of the uniform law on
`[a, a (μ + r) / (μ - r)]`. -/
theorem dual_init_mean {μ r : ℝ} (hr : r < μ) (a : ℝ) :
    (a + a * (μ + r) / (μ - r)) / 2 = a * μ / (μ - r) := by
  have : μ - r ≠ 0 := by linarith
  field_simp
  ring

/-- The limit factor `(μ - r) / a` sends `[a, a (μ + r) / (μ - r)]` onto `[μ - r, μ + r]`. -/
theorem dual_init_endpoints {μ r a : ℝ} (hr : r < μ) (ha : a ≠ 0) :
    (μ - r) / a * a = μ - r ∧ (μ - r) / a * (a * (μ + r) / (μ - r)) = μ + r := by
  have : μ - r ≠ 0 := by linarith
  constructor <;> field_simp

/-- The limit factor applied to the mean of the uniform law. -/
theorem dual_init_factor {μ r a x : ℝ} (hr : r < μ) (ha : a ≠ 0) (hμ : μ ≠ 0) :
    μ * x / (a * μ / (μ - r)) = (μ - r) / a * x := by
  have : μ - r ≠ 0 := by linarith
  field_simp

/-- The deterministic limit behind the dual initialization: if `S N / N → m ≠ 0` then
`μ N x / S N → μ x / m`. -/
theorem tendsto_dual_init {S : ℕ → ℝ} {m : ℝ} (μ x : ℝ) (hm : m ≠ 0)
    (hS : Tendsto (fun N : ℕ => S N / N) atTop (𝓝 m)) :
    Tendsto (fun N : ℕ => μ * N * x / S N) atTop (𝓝 (μ * x / m)) := by
  have h : ∀ N : ℕ, μ * N * x / S N = μ * x / (S N / N) := by
    intro N
    rcases eq_or_ne (N : ℝ) 0 with hN | hN
    · simp [hN]
    · rw [div_div_eq_mul_div]
      congr 1
      ring
  simp_rw [h]
  exact Tendsto.div tendsto_const_nhds hS hm

/-! ## Probability and calculus -/

omit [AddCommGroup G] in
/-- A smooth thresholding function is measurable, being monotone. -/
theorem SmoothThreshold.measurable (ξ : SmoothThreshold) : Measurable fun y => ξ y :=
  ξ.monotone.measurable

omit [AddCommGroup G] in
/-- For a law symmetric around `0`, the expectation of a smooth thresholding function is `1/2`. -/
theorem integral_smoothThreshold_of_symmetric (ξ : SmoothThreshold)
    (P : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure P]
    (hsym : P.map (fun y => -y) = P) :
    ∫ y, ξ y ∂P = 1 / 2 := by
  have hint : MeasureTheory.Integrable (fun y => ξ y) P :=
    MeasureTheory.Integrable.of_bound ξ.measurable.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (ξ.nonneg y)]
        exact ξ.le_one y)
  have h1 : ∫ y, ξ (-y) ∂P = ∫ y, ξ y ∂P := by
    conv_rhs => rw [← hsym]
    rw [MeasureTheory.integral_map measurable_neg.aemeasurable ξ.measurable.aestronglyMeasurable]
  have h2 : ∫ y, ξ (-y) ∂P = 1 - ∫ y, ξ y ∂P := by
    simp_rw [ξ.binary_odd]
    rw [MeasureTheory.integral_sub (MeasureTheory.integrable_const _) hint]
    simp
  linarith

omit [AddCommGroup G] in
/-- The derivative at `0` of the normalized hyperbolic tangent is `1/2`. -/
theorem deriv_normalizedTanh_zero : deriv (fun t => normalizedTanh t) 0 = 1 / 2 := by
  have h1 : HasDerivAt (fun t : ℝ => 2 * t) 2 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul 2
  have h2 := (Real.hasDerivAt_sigmoid (2 * 0)).scomp (0 : ℝ) h1
  have h3 : (fun t => normalizedTanh t) = Real.sigmoid ∘ fun t : ℝ => 2 * t := rfl
  rw [h3, h2.deriv]
  simp [Real.sigmoid_zero]
  norm_num

/-- Dual initialization, almost sure limit (strong law of large numbers): for independent,
identically distributed, integrable variables with a nonzero mean, `μ N X_i / S_N` tends to
`μ X_i / 𝔼[X₀]` for every `i`, almost surely. -/
theorem dual_init_ae {Ω' : Type*} [MeasureTheory.MeasureSpace Ω']
    [MeasureTheory.IsProbabilityMeasure (MeasureTheory.volume : MeasureTheory.Measure Ω')]
    (X : ℕ → Ω' → ℝ) (hint : MeasureTheory.Integrable (X 0))
    (hindep : Pairwise (Function.onFun ProbabilityTheory.IndepFun X))
    (hident : ∀ i, ProbabilityTheory.IdentDistrib (X i) (X 0)) (hm : (∫ ω, X 0 ω) ≠ 0)
    (μ : ℝ) :
    ∀ᵐ ω, ∀ i, Filter.Tendsto
      (fun N : ℕ => μ * N * X i ω / ∑ j ∈ Finset.range N, X j ω) Filter.atTop
      (nhds (μ * X i ω / ∫ ω, X 0 ω)) := by
  filter_upwards [ProbabilityTheory.strong_law_ae X hint hindep hident] with ω hω i
  refine tendsto_dual_init (S := fun N => ∑ j ∈ Finset.range N, X j ω) μ (X i ω) hm ?_
  simpa [div_eq_inv_mul] using hω

end Bimonn
