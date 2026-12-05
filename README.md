# bimonn-verif

Lean 4 formalization of the theory of Binary Morphological Neural Networks (BiMoNN),
from the PhD thesis of Théodore Aouad, "A Foundation For Binary Morphological Neural
Networks" (Université Paris-Saclay, 2024).

The goal is to state and machine-check the results of chapter 4 (equivalence between
thresholded convolutions and binary dilations and erosions, almost binary images, the
BiSE neuron), then chapter 5 (binarization).

## Status

| Manuscript | Statement | Lean | File |
|---|---|---|---|
| Def. 2.3 | Convolution `I ⋆ W` | `conv` | `Morphology.lean` |
| Def. 2.11 | Binary dilation and erosion | `dilation`, `erosion`, `dilation_eq_add`, `erosion_eq_compl_dilation_compl` | `Morphology.lean` |
| Prop. 2.4 | `X ⊕ S = (𝟙_X ⋆ 𝟙_S ≥ 1)`, `X ⊖ S = (𝟙_X ⋆ 𝟙_S ≥ \|S\|)` | `dilation_eq_conv_indicator`, `erosion_eq_conv_indicator` | `Binary.lean` |
| Prop. 4.1 | Equivalence for binary images, nonnegative weights | `binary_dilation_equiv_of_nonneg`, `binary_erosion_equiv_of_nonneg` | `Binary.lean` |
| Prop. 4.2 | Equivalence for binary images, real weights | `binary_dilation_equiv`, `binary_erosion_equiv` | `Binary.lean` |
| Def. 4.1 | Almost binary images, `X_I` | `AlmostBinary`, `binarize` | `AlmostBinary.lean` |
| Rem. 4.1, 4.2 | Binary images are almost binary; monotonicity in `α` | `almostBinary_indicator`, `AlmostBinary.mono` | `AlmostBinary.lean` |
| Thm. 4.1 | Bounds `L⊕`, `U⊕`, `L⊖`, `U⊖` | `lowerDil`, `upperDil`, `lowerEro`, `upperEro`, `lower`, `upper` | `Bounds.lean` |
| Lemma 4.1 | Local form of Theorem 4.1 (one pixel, the vector of values seen by the kernel) | `local_equiv_strict`, `local_equiv_large` | `Local.lean` |
| Thm. 4.1 | Almost binary morphological equivalence, strict threshold | `morpho_equiv_strict` (`dilation_equiv_strict`, `erosion_equiv_strict`) | `Equivalence.lean` |
| Thm. 4.1 | Same, large threshold | `morpho_equiv_large` (`dilation_equiv_large`, `erosion_equiv_large`) | `Equivalence.lean` |
| Thm. 4.1 | Activated weights are positive on `S`, activated bias is nonnegative | `weights_pos_of_activated`, `bias_nonneg_of_activated`, `bias_pos_of_activated` | `Bounds.lean` |
| Prop. 4.3 | Activation for `α₁` gives activation for `α₂ ≥ α₁` (direction corrected) | `activated_of_le` | `Equivalence.lean` |
| Prop. 4.4 | Unicity of activation | `apply_eq_of_activated`, `unicity_of_activated` | `Activation.lean` |
| Prop. 4.5 | Bias below (dilation) or above (erosion) half the sum of the weights | `bias_lt_half_sum_of_activated_dil`, `half_sum_le_bias_of_activated_ero` | `Activation.lean` |
| Prop. 4.6, Cor. 4.3 | Duality of the activation | `activated_dil_iff_activated_ero`, `forall_dilation_iff_forall_erosion` | `Activation.lean` |
| Prop. 4.7 | The thresholded convolution only depends on the binary image | `thresholded_conv_eq_of_binarize_eq` | `Activation.lean` |
| Cor. 4.1 | The two thresholded convolutions are dual (large threshold on the dual side) | `thresholded_conv_dual` | `Activation.lean` |
| Prop. 4.8, Rem. 4.6 | Activated weights exist iff `α > (\|S\| - 1) / (2 (\|S\| + 1))` (strict) | `exists_activated_iff`, `exists_activated_half` | `Activation.lean` |
| Def. 4.2 | Smooth thresholding function | `SmoothThreshold`, `normalizedTanh` | `BiSE.lean`, `NormalizedTanh.lean` |
| Def. 4.3 | BiSE neuron | `bise` | `BiSE.lean` |
| Cor. 4.2 | Almost binary output, commutation with the threshold | `almostBinary_bise`, `binarize_bise`, `binarize_bise_of_neg` | `BiSE.lean` |
| Prop. 4.9 | BiSE duality: `χ₁(1 - I) = 1 - χ₂(I)` | `bise_one_sub` | `BiSE.lean` |
| Def. 4.6 | Self-dual losses (MSE, BCE); the derivative of a smooth threshold is even | `SelfDualLoss`, `selfDualLoss_mse`, `selfDualLoss_bce`, `SmoothThreshold.deriv_neg`, `loss_dual_scenario` | `DualityHypothesis.lean` |
| Sec. 4.2.3 and 4.4 | Derivatives of the BiSE output (bias, scaling factor, one weight); loss of the dual training scenario; opposite bias gradients at the neutral bias | `hasDerivAt_bise_bias`, `hasDerivAt_bise_scale`, `hasDerivAt_bise_weight`, `datasetLoss_dual`, `deriv_datasetLoss_dual_bias_half` | `Gradients.lean` |
| Def. 4.5 | Duality hypothesis for gradient descent: mirrored runs of the dual BiSE stay mirrored | `gd_mirror`, `gd_mirror_half`, `datasetLoss_dual_normalized`, `deriv_datasetLoss_dual_normalized_weights` | `Gradients.lean` |
| Def. 4.7, Prop. 4.10, Rem. 4.8 | Dual BiSE and its duality | `dualBise`, `dualBise_one_sub`, `bias_lt_half_of_activated_dil_of_sum_eq` | `Reparametrization.lean` |
| Def. 4.9 | Positive reparametrization (softplus) | `softplus`, `posWeights_pos` | `Reparametrization.lean` |
| Prop. 4.11 | Bias above the sum of the weights: output below 1/2; bias below the smallest weight: dilation by the whole support (statement corrected) | `bise_lt_half_of_sum_lt`, `half_lt_bise_of_lt_inf`, `binarize_bise_indicator_of_lt_inf` | `Reparametrization.lean` |
| Prop. 4.12, Def. 4.11 | Range of an activated bias (statement corrected); clipped bias | `bias_lt_sum_of_activated`, `inf_le_bias_of_activated_dil`, `inf_le_bias_of_activated_ero`, `clampBias`, `not_activated_full_dilation_of_inf_le` | `Reparametrization.lean` |
| Def. 4.10, Alg. PR | Projection on `C_b`, inverse softplus, the projection step; `C_b` is not symmetric under the duality | `clamp`, `abs_sub_clamp_le`, `softplusInv`, `prStep`, `softplus_prStep_mem`, `dual_prUpper_lt_prLower`, `not_activated_full_dilation_prStep` | `Projection.lean` |
| Prop. 4.13 | Union and intersection as thresholded sums of indicators | `iUnion_eq_sum_indicator`, `iInter_eq_sum_indicator` | `Layers.lean` |
| Def. 4.13 | Layer Intersection Union (LUI): equivalence, almost binary output | `lui`, `lui_equiv_strict`, `almostBinary_lui`, `binarize_lui`, `binarize_lui_of_neg` | `Layers.lean` |
| Prop. 4.14 | A LUI is a BiSE along the channel axis | `lui_eq_bise` | `Layers.lean` |
| Def. 4.16, Prop. 4.15 | BiSE layer (BiSEL): almost binary output with an explicit parameter, morphological reading | `Bisel`, `Bisel.Activated`, `Bisel.Activated.almostBinary_apply`, `Bisel.Activated.binarize_apply` | `Layers.lean` |
| Def. 4.17, Prop. 4.16 | Network (BiMoNN): almost binary output through the layers | `bimonn`, `MapsAB`, `mapsAB_bimonn` | `Layers.lean` |

| Sec. 4.5 | Initialization: algebra of the chosen mean and variance, positive initial weights, `K = 2 ξ⁻¹(h)`, expectation 1/2 for a symmetric law, limit of the dual initialization (strong law of large numbers) | `initMean_bounds`, `initVar_pos`, `sqrt_three_initVar_lt`, `initMean_initScale_mul`, `integral_smoothThreshold_of_symmetric`, `dual_init_ae` | `Initialization.lean` |

All of the above is proved: no `sorry`, and only the three standard axioms of Lean
(`propext`, `Classical.choice`, `Quot.sound`).

Chapter 4 is covered. What is left out of it, on purpose: the variance recurrence of the
initialization (it relies on a piecewise linear approximation of the threshold and on
independence assumptions), a proof that the classical BiSE fails the duality hypothesis (only the
structural identity `datasetLoss_dual` is proved), and optimizers other than plain gradient
descent. Chapter 5 is started: Proposition 5.1 (Linear Check) is in `Bimonn/LinearCheck.lean`,
Proposition 5.3 (the closed set of activated parameters is nonempty, closed and convex) is in
`Bimonn/ActivatedSet.lean`, Proposition 5.2 (Lebesgue measure of the activated sets with
weights in the unit cube) is in `Bimonn/ActivatedMeasure.lean`, on top of two analysis lemmas in
`Bimonn/SimplexVolume.lean`, and Proposition 5.4 (projecting nonnegative weights on the activated
set gives nonnegative weights, and reduces to linear constraints) is in
`Bimonn/ProjectionActivated.lean`, and Proposition 5.5 (the closest activated set is found among
the sets made of the largest target weights) is in `Bimonn/ProjectionThreshold.lean`, and
Propositions 5.6 and 5.7 (projection on the set of constant weights) are in
`Bimonn/ProjectionConstant.lean`. The claim of Section 5.3.1 (two neurons in sequence can be
activated for any two structuring elements) is in `Bimonn/Sequential.lean`. This covers the
mathematical statements of chapter 5. Existence and uniqueness of the projection on the
activated set, and the algorithms as programs, are not formalized.

## Modelling choices

* The pixel grid is any additive commutative group `G` (`ℤ ^ d` in the manuscript).
* Images are functions `G → ℝ` on the **whole** grid: there is no border and no padding.
  With a finite image support and zero padding, the statements need care near the border
  (a to-do note in the LaTeX source of the proof of Proposition 2.4 says so).
* The weights are a function `W : G → ℝ` with a finite support `Ω : Finset G`; the
  structuring element is a nonempty `S ⊆ Ω`.
* `[w]₊ = max w 0` and `[w]₋ = min w 0`.
* A smooth thresholding function is strictly increasing, as in Definition 4.2, where
  "increasing" is meant strictly (with a function that is flat around `0`, Corollary 4.2
  fails). Almost everywhere differentiability is not needed so far.

## Differences with the manuscript found while formalizing

The Lean statements below are machine-checked (counterexamples in `Bimonn/Errata.lean`). They
concern the manuscript as defended (final PDF of July 2024), whose numbering is used throughout
this repository. The author has reviewed and accepted them, and they are corrected in the LaTeX
source of the manuscript since 5 December 2026.

* Equation (4.31): the closed form printed for `U⊖` is not `∑ W - L⊕` when `α < 1/2`. The
  correct closed form is `(1/2 + α) ∑_{s ∈ S} [W s]₊ + ∑_{k ∈ Ω} [W k]₋` (`upperEro_eq`).
  Counterexample: `upperEro_printed_closed_form_wrong`.
* Theorem 4.1, "`b > 0`": for `α = 1/2` the bias `0` can be activated (`zero_bias_activated`).
  The bias is nonnegative in general, and positive when `α < 1/2`.
* Proposition 4.3 is stated in the wrong direction: for `α₁ ≤ α₂`, activation for `α₁`
  implies activation for `α₂` (`activated_of_le`), not the converse
  (`activation_not_antitone`).
* Corollary 4.1: the dual of the thresholded convolution `I ⋆ W > b` is `I ⋆ W ≥ ∑ W - b`,
  with a large threshold. With a strict threshold, as printed, the result depends on the
  almost binary representative at the boundary `b = L⊕`
  (`strict_dual_threshold_depends_on_representative`).
* Proposition 4.8: the inequality is strict (`exists_activated_iff`), and the set (4.37),
  written with two large inequalities, always contains the zero weights
  (`zero_weights_closed_bounds`).
* Proposition 4.11: the two conclusions are swapped. A bias above the sum of the weights gives
  an output below 1/2 everywhere; a bias `0 ≤ b` below the smallest weight gives the dilation
  by the whole support, not a constant (`binarize_bise_indicator_of_lt_inf`).
* Proposition 4.12: an activated bias can be below the smallest weight, for a dilation by the
  whole support (`activated_full_dilation_bias_lt_min`). Consequence: with a bias kept above
  the smallest weight (projected reparametrizations), the dilation by the whole support is
  never activated (`not_activated_full_dilation_of_inf_le`). The corrected manuscript adds a
  proposition, proved here: an activated bias satisfies `0 ≤ b ≤ ∑ W` in every case and
  `min W ≤ b ≤ ∑ W - min W` when `S ≠ Ω` (`bias_nonneg_of_lower_le`,
  `bias_le_sum_of_le_upper`, `bias_le_sum_sub_inf_of_activated_dil`,
  `bias_le_sum_sub_inf_of_activated_ero`), and the symmetric interval
  `[min W / 2, ∑ W - min W / 2]` meets every nonempty activation interval
  (`exists_activated_dil_mem_symInterval`, `exists_activated_ero_mem_symInterval`).
* Corollary 4.2: the commutation `(χ(I) > 1/2) = X_I ⋄ S` needs `L⋄ ≤ b < U⋄` when `p > 0`
  and `L⋄ < b ≤ U⋄` when `p < 0` (then it gives the complement). The output is almost binary
  with a positive parameter when `L⋄ < b < U⋄`.

Differences in chapter 5, found on 5 December 2026. The one on the Linear Check is accepted by
the author and corrected in the source of the manuscript. The points on Propositions 5.2 and
5.6 do not change any result and are corrected in the source as well. The differences on
Propositions 5.5 and 5.7 are not yet reviewed by the author:

* Proposition 5.1 (Linear Check) writes `S = (W > τ⋄)` for both operations. This holds for
  the dilation with `L⊕ ≤ b < U⊕` (`linear_check_dil_strict`). For the erosion with
  `L⊖ ≤ b < U⊖` the threshold is large, `S = (W ≥ τ⊖)` (`linear_check_ero_strict`): at the
  bound `b = L⊖` the strict threshold misses the smallest weight of `S`
  (`linear_check_ero_printed_fails`). Strict and large thresholds are exchanged with the other
  version of the activation inequality (`linear_check_dil_large`, `linear_check_ero_large`).
* Proposition 5.2 (measure of activated sets): the statement is proved as printed
  (`volume_activatedCube_beta`, `volume_activatedCubeAll`), with the closed forms
  `|S|! / (|Ω| + 1)!` (`volume_activatedCube`) and `1 / (n + 1) * ∑_{j < n} 1 / j!`
  (`volume_activatedCubeAll_eq`). Only one step of the written proof differs: it says that the
  sets `A⊕,S₁` and `A⊕,S₂` are disjoint, by unicity of the activation. With both inequalities
  large they are not, since all of them contain `(0, 0)` (`zero_mem_activatedCube`); their
  intersection has measure zero (`volume_inter_activatedCube`), which is enough to add the
  measures.
* Proposition 5.5 says that some minimizer `S` of the distance to the activated sets is a
  thresholded set `S_k = {s | Ŵ s ≥ Ŵ k}`. This holds when the target weights are pairwise
  different (`exists_thresholdSet_sqDist_le_of_injOn`, `exists_thresholdSet_isMin`). It fails
  when two target weights are equal (`threshold_fails_with_ties`): with three weights equal to
  `1` and a bias `3 / 2`, the only thresholded set is the whole support, and the erosion by two
  positions is strictly closer. The statement that holds in every case: sort the positions by
  decreasing target weight, ties broken by any rule; some prefix of that order is a minimizer
  (`exists_thresholdSet_sqDist_le`, from the exchange statement `exists_topSet_sqDist_le`). In
  the written proof, the step that concludes that the swapped set is also a minimizer needs one
  more fact: in an activated point, a weight inside `S` is at least a weight outside `S`
  (`weight_le_of_mem_activatedSet`, `weight_eq_of_isMin`).
* Proposition 5.6: the closed form printed for `d(Ŵ, Ã_S)` is the squared distance
  (`isLeast_sqDistConst`). Nonnegative weights are not needed: the sum of the weights on `S`
  being nonnegative is enough, and when it is nonpositive the best constant is `0`
  (`isLeast_sqDistConst_of_nonpos`).
* Proposition 5.7 needs weights that are not all zero. Then a maximizer `S` of the objective
  has all its weights strictly above the weights outside (`lt_of_isMax_constObj`), hence is a
  thresholded set, ties included (`exists_eq_thresholdSet_of_isMax_constObj`). With zero weights
  every set is a maximizer (`isMax_constObj_not_thresholdSet`). The strict inequality comes from
  the strict version of Lemma 5.4 (`sqrt_add_sub_one_lt`).

## Numbering

Statement and equation numbers in this repository are those of the **defended manuscript**
(final PDF, July 2024). The corrected source of the manuscript (December 2026) inserts one
proposition and four remarks in chapter 4, which shifts some numbers:

| Defended PDF (used here) | Corrected source |
|---|---|
| Theorem 4.1, Lemmas 4.1 to 4.4, Corollaries 4.1 to 4.3, Definitions 4.1 to 4.17 | unchanged |
| Propositions 4.1 to 4.12 | unchanged |
| (new: general bounds of an activated bias, symmetric interval) | Proposition 4.13 |
| Propositions 4.13, 4.14, 4.15, 4.16, 4.17 | Propositions 4.14, 4.15, 4.16, 4.17, 4.18 |
| Remarks 4.1 to 4.5 | unchanged |
| Remark 4.6 | Remark 4.8 |
| Remarks 4.7, 4.8 | Remarks 4.10, 4.11 |
| Remarks 4.9 to 4.13 | Remarks 4.13 to 4.17 |
| (new remarks) | Remarks 4.6, 4.7, 4.9, 4.12 |
| Equations up to (4.37) | unchanged |
| Later equations | may be shifted (new equations are inserted from the proof of Theorem 4.1 on) |

Chapters other than chapter 4 keep their numbering.

## Layout

| File | Content |
|---|---|
| `Bimonn/FirstSteps.lean` | Three warm-up statements. |
| `Bimonn/Morphology.lean` | Convolution, dilation, erosion, duality. |
| `Bimonn/AlmostBinary.lean` | Almost binary images, associated binary image, indicator images. |
| `Bimonn/Bounds.lean` | The four activation bounds and their consequences on weights and bias. |
| `Bimonn/Local.lean` | Local form of Theorem 4.1 (Lemma 4.1), without any group structure. |
| `Bimonn/Equivalence.lean` | Theorem 4.1. |
| `Bimonn/Binary.lean` | Propositions 2.4, 4.1 and 4.2 as corollaries of Theorem 4.1 at `α = 1/2`. |
| `Bimonn/Activation.lean` | Properties of the activation inequalities: Propositions 4.4 to 4.8, Corollary 4.1. |
| `Bimonn/BiSE.lean` | Smooth thresholding functions, the BiSE neuron, Corollary 4.2, Proposition 4.9. |
| `Bimonn/Reparametrization.lean` | Positive, projected and dual reparametrizations; Propositions 4.10 to 4.12. |
| `Bimonn/DualityHypothesis.lean` | Self-dual losses and the dual training scenario. |
| `Bimonn/Gradients.lean` | Derivatives of the BiSE output, dual training scenario, duality hypothesis for gradient descent. |
| `Bimonn/Projection.lean` | The projection step of the projected reparametrization. |
| `Bimonn/Layers.lean` | LUI, BiSEL and BiMoNN; Propositions 4.13 to 4.16. |
| `Bimonn/Initialization.lean` | The exact part of the initialization section. |
| `Bimonn/LinearCheck.lean` | Chapter 5, Proposition 5.1: the structuring element is recovered by thresholding the weights. |
| `Bimonn/ActivatedSet.lean` | Chapter 5, Proposition 5.3: the closed set of activated parameters is nonempty, closed and convex. |
| `Bimonn/SimplexVolume.lean` | Two analysis lemmas for Proposition 5.2: the beta integral `∫₀¹ t^m (1 - t)^n dt = m! n! / (m + n + 1)!` and the volume `x^n / n!` of the corner simplex. |
| `Bimonn/ActivatedMeasure.lean` | Chapter 5, Proposition 5.2: Lebesgue measure of the activated sets with weights in the unit cube, for one structuring element and for all of them. |
| `Bimonn/ProjectionActivated.lean` | Chapter 5, Proposition 5.4: the closest activated point to nonnegative weights has nonnegative weights; equivalence with the problem with linear constraints. |
| `Bimonn/ProjectionThreshold.lean` | Chapter 5, Proposition 5.5 and Lemma 5.1: an activated point can be rearranged, without moving away from the target, into one activated for a set made of the largest target weights; thresholded sets when the target weights are pairwise different; counterexample with equal weights. |
| `Bimonn/ProjectionConstant.lean` | Chapter 5, Propositions 5.6 and 5.7, Lemmas 5.2 to 5.4: distance to the weights constant on `S`, and the best `S` is a thresholded set when the weights are nonnegative and not all zero. |
| `Bimonn/Sequential.lean` | Chapter 5, Section 5.3.1, and the limit (4.129): the output parameter tends to `1/2` when the scaling factor grows, and for any two operations and structuring elements some sequence of two neurons computes their composition. |
| `Bimonn/NormalizedTanh.lean` | The normalized hyperbolic tangent is a smooth thresholding function. |
| `Bimonn/Errata.lean` | Machine-checked counterexamples to details of the manuscript. |

## Build

Requires [elan](https://github.com/leanprover/elan). Then:

```sh
lake exe cache get   # download the precompiled Mathlib
lake build
```

A successful build means every statement in the library has been checked by the Lean kernel.

## License

Apache 2.0, see [LICENSE](LICENSE).
