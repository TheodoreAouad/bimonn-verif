/-
Copyright (c) 2026 Théodore Aouad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Théodore Aouad
-/
module

public import Bimonn.Local
public import Bimonn.BiSE

/-!
# Layers and networks

Sections 4.3 and 4.4 of the manuscript: the Layer Intersection Union (LUI, Definition 4.13),
the BiSE layer (BiSEL, Definition 4.16) and the network (BiMoNN, Definition 4.17), together with
the almost binary output of each (Propositions 4.15 and 4.16).

Channels are indexed by a type `ι`; pixels live in a type `E` (no structure is needed for the
LUI).

## Main results

* `iUnion_eq_sum_indicator`, `iInter_eq_sum_indicator`: Proposition 4.13.
* `lui_equiv_strict`: the LUI analogue of Theorem 4.1.
* `binarize_lui`, `binarize_lui_of_neg`, `almostBinary_lui`: the activated LUI.
* `lui_eq_bise`: Proposition 4.14.
* `Bisel.Activated.almostBinary_apply`: Proposition 4.15, with the explicit parameter
  `Bisel.Activated.outParam`.
* `mapsAB_bimonn`: Proposition 4.16.

## Numbering

Statement numbers are those of the defended manuscript (final PDF, July 2024). The corrected
source of the manuscript (December 2026) inserts one proposition and four remarks in chapter 4:
see the section "Numbering" of the README for the correspondence.
-/

@[expose] public section

noncomputable section

open Finset

namespace Bimonn

/-! ## Proposition 4.13: unions and intersections as thresholded sums -/

/-- An indicator image is nonnegative. -/
theorem indicator_nonneg' {E : Type*} (X : Set E) (g : E) : 0 ≤ indicator X g := by
  by_cases h : g ∈ X
  · rw [indicator_of_mem h]
    exact zero_le_one
  · rw [indicator_of_notMem h]

/-- An indicator image is at most `1`. -/
theorem indicator_le_one' {E : Type*} (X : Set E) (g : E) : indicator X g ≤ 1 := by
  by_cases h : g ∈ X
  · rw [indicator_of_mem h]
  · rw [indicator_of_notMem h]
    exact zero_le_one

/-- Proposition 4.13: a union is a thresholded sum of indicators. -/
theorem iUnion_eq_sum_indicator {ι E : Type*} (X : ι → Set E) (T : Finset ι) :
    (⋃ i ∈ T, X i) = {g | 1 ≤ ∑ i ∈ T, indicator (X i) g} := by
  ext g
  rw [Set.mem_iUnion₂]
  change (∃ i, ∃ _ : i ∈ T, g ∈ X i) ↔ 1 ≤ ∑ i ∈ T, indicator (X i) g
  constructor
  · rintro ⟨i, hi, hg⟩
    have h1 : indicator (X i) g ≤ ∑ j ∈ T, indicator (X j) g :=
      Finset.single_le_sum (f := fun j => indicator (X j) g) (fun j _ => indicator_nonneg' _ g) hi
    rw [indicator_of_mem hg] at h1
    exact h1
  · intro h
    by_contra hc
    have h0 : ∑ i ∈ T, indicator (X i) g = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      apply indicator_of_notMem
      exact fun hg => hc ⟨i, hi, hg⟩
    rw [h0] at h
    exact absurd h (by norm_num)

/-- Proposition 4.13: an intersection is a thresholded sum of indicators. -/
theorem iInter_eq_sum_indicator {ι E : Type*} (X : ι → Set E) (T : Finset ι) :
    (⋂ i ∈ T, X i) = {g | (T.card : ℝ) ≤ ∑ i ∈ T, indicator (X i) g} := by
  ext g
  rw [Set.mem_iInter₂]
  change (∀ i, i ∈ T → g ∈ X i) ↔ (T.card : ℝ) ≤ ∑ i ∈ T, indicator (X i) g
  constructor
  · intro h
    have h1 : ∑ i ∈ T, indicator (X i) g = ∑ _i ∈ T, (1 : ℝ) :=
      Finset.sum_congr rfl fun i hi => indicator_of_mem (h i hi)
    rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  · intro h i hi
    by_contra hg
    have hlt : ∑ j ∈ T, indicator (X j) g < ∑ _j ∈ T, (1 : ℝ) :=
      Finset.sum_lt_sum (fun j _ => indicator_le_one' _ g)
        ⟨i, hi, by rw [indicator_of_notMem hg]; exact zero_lt_one⟩
    rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hlt
    linarith

/-- Union (`Op.dil`) or intersection (`Op.ero`) of the channels of `T`. -/
def Op.combine {ι E : Type*} (op : Op) (X : ι → Set E) (T : Finset ι) : Set E :=
  match op with
  | .dil => ⋃ i ∈ T, X i
  | .ero => ⋂ i ∈ T, X i

/-! ## The Layer Intersection Union -/

/-- The Layer Intersection Union (Definition 4.13):
`LUI(x)(g) = ξ (p * (∑ i ∈ Ω, x i g * C i - b))`, with `Ω` the set of input channels. -/
def lui {ι E : Type*} (ξ : SmoothThreshold) (C : ι → ℝ) (Ω : Finset ι) (b p : ℝ)
    (x : ι → E → ℝ) (g : E) : ℝ :=
  ξ (p * (∑ i ∈ Ω, x i g * C i - b))

/-- A pixel is in the union or intersection of the binarized channels exactly when `op.holds`
holds on the vector of the values of the channels at this pixel. -/
theorem mem_combine_iff {ι E : Type*} (op : Op) (x : ι → E → ℝ) (T : Finset ι)
    (g : E) :
    g ∈ op.combine (fun i => binarize (x i)) T ↔ op.holds (binarize fun i => x i g) T := by
  cases op
  · change g ∈ ⋃ i ∈ T, binarize (x i) ↔ ∃ s ∈ T, s ∈ binarize fun i => x i g
    rw [Set.mem_iUnion₂]
    exact ⟨fun ⟨i, hi, h⟩ => ⟨i, hi, h⟩, fun ⟨i, hi, h⟩ => ⟨i, hi, h⟩⟩
  · change g ∈ ⋂ i ∈ T, binarize (x i) ↔ ∀ s ∈ T, s ∈ binarize fun i => x i g
    rw [Set.mem_iInter₂]
    exact Iff.rfl

/-- The LUI analogue of Theorem 4.1. -/
theorem lui_equiv_strict {ι E : Type*} [DecidableEq ι] [Nonempty E] (op : Op) {α : ℝ}
    (hα : 0 < α) (hα' : α ≤ 1 / 2) (C : ι → ℝ) {Ω T : Finset ι} (hTΩ : T ⊆ Ω)
    (hT : T.Nonempty) (b : ℝ) :
    (∀ x : ι → E → ℝ, (∀ i, AlmostBinary α (x i)) →
        op.combine (fun i => binarize (x i)) T = {g | b < ∑ i ∈ Ω, x i g * C i}) ↔
      lower op C Ω T hT α ≤ b ∧ b < upper op C Ω T hT α := by
  rw [← local_equiv_strict op hα hα' C hTΩ hT b]
  constructor
  · intro H a ha
    obtain ⟨g⟩ := ‹Nonempty E›
    have h := H (fun i _ => a i) (fun i _ => ha i)
    have hg := Set.ext_iff.1 h g
    rw [mem_combine_iff] at hg
    exact hg
  · intro H x hx
    ext g
    rw [mem_combine_iff]
    exact H (fun i => x i g) (fun i => hx i g)

section Activated

variable {ι E : Type*} (ξ : SmoothThreshold)

/-- For `p > 0`, the output of a LUI is above `1/2` exactly where the sum is above the bias. -/
theorem half_lt_lui_iff {C : ι → ℝ} {Ω : Finset ι} {b p : ℝ} (hp : 0 < p) {x : ι → E → ℝ}
    {g : E} : 1 / 2 < lui ξ C Ω b p x g ↔ b < ∑ i ∈ Ω, x i g * C i := by
  rw [lui, ξ.half_lt_iff, mul_pos_iff_of_pos_left hp, sub_pos]

/-- For `p < 0`, the output of a LUI is above `1/2` exactly where the sum is below the bias. -/
theorem half_lt_lui_iff_of_neg {C : ι → ℝ} {Ω : Finset ι} {b p : ℝ} (hp : p < 0)
    {x : ι → E → ℝ} {g : E} : 1 / 2 < lui ξ C Ω b p x g ↔ ∑ i ∈ Ω, x i g * C i < b := by
  rw [lui, ξ.half_lt_iff]
  constructor
  · intro h'
    by_contra hcon
    have : p * (∑ i ∈ Ω, x i g * C i - b) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hp.le (by linarith)
    linarith
  · intro h'
    exact mul_pos_of_neg_of_neg hp (by linarith)

/-- Changing the sign of the scaling factor complements the output of a LUI. -/
theorem lui_neg_scale {C : ι → ℝ} {Ω : Finset ι} {b p : ℝ} {x : ι → E → ℝ} {g : E} :
    lui ξ C Ω b (-p) x g = 1 - lui ξ C Ω b p x g := by
  rw [lui, lui, neg_mul, ξ.binary_odd]

/-- Thresholding the output of an activated LUI gives the union or the intersection (`p > 0`). -/
theorem binarize_lui [DecidableEq ι] (op : Op) {α : ℝ}
    (hα : 0 < α) {C : ι → ℝ} {Ω T : Finset ι} (hTΩ : T ⊆ Ω) (hT : T.Nonempty) {b p : ℝ}
    (hL : lower op C Ω T hT α ≤ b) (hU : b < upper op C Ω T hT α) (hp : 0 < p)
    {x : ι → E → ℝ} (hx : ∀ i, AlmostBinary α (x i)) :
    binarize (lui ξ C Ω b p x) = op.combine (fun i => binarize (x i)) T := by
  ext g
  rw [mem_binarize, half_lt_lui_iff ξ hp, mem_combine_iff]
  constructor
  · intro hg
    by_contra hcon
    have := sum_le_lower op hα hTΩ hT (fun i => hx i g) hcon (W := C)
    linarith
  · intro hg
    exact lt_of_lt_of_le hU (upper_le_sum op hα hTΩ hT (fun i => hx i g) hg)

/-- For `p < 0` it gives the complement. -/
theorem binarize_lui_of_neg [DecidableEq ι] (op : Op)
    {α : ℝ} (hα : 0 < α) {C : ι → ℝ} {Ω T : Finset ι} (hTΩ : T ⊆ Ω) (hT : T.Nonempty)
    {b p : ℝ} (hL : lower op C Ω T hT α < b) (hU : b ≤ upper op C Ω T hT α) (hp : p < 0)
    {x : ι → E → ℝ} (hx : ∀ i, AlmostBinary α (x i)) :
    binarize (lui ξ C Ω b p x) = (op.combine (fun i => binarize (x i)) T)ᶜ := by
  ext g
  rw [mem_binarize, half_lt_lui_iff_of_neg ξ hp, Set.mem_compl_iff, mem_combine_iff]
  constructor
  · intro hg hmem
    have := upper_le_sum op hα hTΩ hT (fun i => hx i g) hmem (W := C)
    linarith
  · intro hg
    exact lt_of_le_of_lt (sum_le_lower op hα hTΩ hT (fun i => hx i g) hg) hL

/-- Almost binary output of a LUI for a positive scaling factor. -/
theorem almostBinary_lui_of_pos [DecidableEq ι] (op : Op)
    {α : ℝ} (hα : 0 < α) {C : ι → ℝ} {Ω T : Finset ι} (hTΩ : T ⊆ Ω) (hT : T.Nonempty)
    {b p : ℝ} (hL : lower op C Ω T hT α < b) (hU : b < upper op C Ω T hT α) (hp : 0 < p)
    {x : ι → E → ℝ} (hx : ∀ i, AlmostBinary α (x i)) :
    AlmostBinary (outputParam ξ p (lower op C Ω T hT α) (upper op C Ω T hT α) b)
      (lui ξ C Ω b p x) := by
  have h1 : p * (lower op C Ω T hT α - b) < 0 := mul_neg_of_pos_of_neg hp (by linarith)
  have h2 : 0 < p * (upper op C Ω T hT α - b) := mul_pos hp (by linarith)
  intro g
  rw [outputParam, abs_of_pos hp, ξ.abs_half_sub_of_neg h1, ξ.abs_half_sub_of_pos h2]
  by_cases hg : op.holds (binarize fun i => x i g) T
  · right
    refine ⟨?_, ξ.le_one _⟩
    have hsum := upper_le_sum op hα hTΩ hT (fun i => hx i g) hg (W := C)
    have hmono : ξ (p * (upper op C Ω T hT α - b)) ≤ lui ξ C Ω b p x g :=
      ξ.monotone (mul_le_mul_of_nonneg_left (by linarith) hp.le)
    have := min_le_right (1 / 2 - ξ (p * (lower op C Ω T hT α - b)))
      (ξ (p * (upper op C Ω T hT α - b)) - 1 / 2)
    linarith
  · left
    refine ⟨ξ.nonneg _, ?_⟩
    have hsum := sum_le_lower op hα hTΩ hT (fun i => hx i g) hg (W := C)
    have hmono : lui ξ C Ω b p x g ≤ ξ (p * (lower op C Ω T hT α - b)) :=
      ξ.monotone (mul_le_mul_of_nonneg_left (by linarith) hp.le)
    have := min_le_left (1 / 2 - ξ (p * (lower op C Ω T hT α - b)))
      (ξ (p * (upper op C Ω T hT α - b)) - 1 / 2)
    linarith

/-- The output of an activated LUI is almost binary, with an explicit parameter. -/
theorem almostBinary_lui [DecidableEq ι] (op : Op)
    {α : ℝ} (hα : 0 < α) {C : ι → ℝ} {Ω T : Finset ι} (hTΩ : T ⊆ Ω) (hT : T.Nonempty)
    {b p : ℝ} (hL : lower op C Ω T hT α < b) (hU : b < upper op C Ω T hT α) (hp : p ≠ 0)
    {x : ι → E → ℝ} (hx : ∀ i, AlmostBinary α (x i)) :
    AlmostBinary (outputParam ξ p (lower op C Ω T hT α) (upper op C Ω T hT α) b)
      (lui ξ C Ω b p x) := by
  rcases lt_or_gt_of_ne hp with hneg | hpos
  · have h := almostBinary_lui_of_pos ξ op hα hTΩ hT hL hU (neg_pos.2 hneg) hx
    have hfun : lui ξ C Ω b p x = fun g => 1 - lui ξ C Ω b (-p) x g := by
      funext g
      rw [lui_neg_scale]
      ring
    have hparam : outputParam ξ p (lower op C Ω T hT α) (upper op C Ω T hT α) b =
        outputParam ξ (-p) (lower op C Ω T hT α) (upper op C Ω T hT α) b := by
      rw [outputParam, outputParam, abs_neg]
    rw [hfun, hparam]
    exact h.one_sub
  · exact almostBinary_lui_of_pos ξ op hα hTΩ hT hL hU hpos hx

end Activated

/-- Proposition 4.14: a LUI is a BiSE on the grid `G × ℤ`, with a kernel along the channel
axis. Channels are indexed by integers. -/
theorem lui_eq_bise {G : Type*} [AddCommGroup G] [DecidableEq G] (ξ : SmoothThreshold)
    (C : ℤ → ℝ) (Ω : Finset ℤ) (b p : ℝ) (x : ℤ → G → ℝ) (g : G) :
    lui ξ C Ω b p x g =
      bise ξ (fun k : G × ℤ => C (-k.2)) (Ω.image fun i => ((0 : G), -i)) b p
        (fun y : G × ℤ => x y.2 y.1) (g, 0) := by
  unfold lui bise conv
  congr 3
  rw [Finset.sum_image (fun i _ j _ h => by simpa using h)]
  apply Finset.sum_congr rfl
  intro i _
  simp

/-! ## Maps between almost binary families -/

/-- `MapsAB f α α'`: the layer `f` sends families of almost binary images of parameter `α` to
families of almost binary images of parameter `α'`. -/
def MapsAB {ι κ E F : Type*} (f : (ι → E → ℝ) → (κ → F → ℝ)) (α α' : ℝ) : Prop :=
  ∀ x, (∀ n, AlmostBinary α (x n)) → ∀ k, AlmostBinary α' (f x k)

/-- Composition of layers that map almost binary families to almost binary families. -/
theorem MapsAB.comp {ι κ μ E F H : Type*} {f : (ι → E → ℝ) → (κ → F → ℝ)}
    {g : (κ → F → ℝ) → (μ → H → ℝ)} {α α' α'' : ℝ} (hf : MapsAB f α α') (hg : MapsAB g α' α'') :
    MapsAB (g ∘ f) α α'' :=
  fun x hx => hg (f x) (hf x hx)

/-! ## The BiSE layer -/

/-- The parameters of a BiSE layer (Definition 4.16) with input channels `ι` and output
channels `κ`: one BiSE neuron per pair `(n, k)`, one LUI per output channel `k`. -/
structure Bisel (ι κ G : Type*) where
  /-- weights of the neuron `(n, k)` -/
  W : ι → κ → G → ℝ
  /-- common support of the weights -/
  Ω : Finset G
  /-- bias of the neuron `(n, k)` -/
  b : ι → κ → ℝ
  /-- scaling factor of the neuron `(n, k)` -/
  p : ι → κ → ℝ
  /-- coefficients of the LUI of the output channel `k` -/
  C : κ → ι → ℝ
  /-- bias of the LUI `k` -/
  bL : κ → ℝ
  /-- scaling factor of the LUI `k` -/
  pL : κ → ℝ

/-- The function computed by a BiSE layer. -/
def Bisel.apply {ι κ G : Type*} [AddCommGroup G] [Fintype ι] (ξ : SmoothThreshold)
    (B : Bisel ι κ G) (x : ι → G → ℝ) : κ → G → ℝ :=
  fun k => lui ξ (B.C k) Finset.univ (B.bL k) (B.pL k)
    fun n => bise ξ (B.W n k) B.Ω (B.b n k) (B.p n k) (x n)

/-- A fully activated BiSE layer, for inputs of parameter `α`: every neuron `(n, k)` is activated
for an operator `op n k` and a structuring element `S n k`, with a bias strictly inside its
bounds; the outputs feeding the LUI `k` are then almost binary of parameter at least `β k`, and
the LUI `k` is activated for `β k`, an operator `opL k` and a set of channels `T k`. -/
structure Bisel.Activated {ι κ G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype ι]
    [DecidableEq ι] (B : Bisel ι κ G) (ξ : SmoothThreshold) (α : ℝ) (β : κ → ℝ) where
  /-- the operator of the neuron `(n, k)` -/
  op : ι → κ → Op
  /-- the structuring element of the neuron `(n, k)` -/
  S : ι → κ → Finset G
  hSΩ : ∀ n k, S n k ⊆ B.Ω
  hS : ∀ n k, (S n k).Nonempty
  hlower : ∀ n k, lower (op n k) (B.W n k) B.Ω (S n k) (hS n k) α < B.b n k
  hupper : ∀ n k, B.b n k < upper (op n k) (B.W n k) B.Ω (S n k) (hS n k) α
  hp : ∀ n k, B.p n k ≠ 0
  hβ : ∀ k, 0 < β k
  hβle : ∀ n k, β k ≤ outputParam ξ (B.p n k)
    (lower (op n k) (B.W n k) B.Ω (S n k) (hS n k) α)
    (upper (op n k) (B.W n k) B.Ω (S n k) (hS n k) α) (B.b n k)
  /-- the operator of the LUI `k` -/
  opL : κ → Op
  /-- the set of channels of the LUI `k` -/
  T : κ → Finset ι
  hT : ∀ k, (T k).Nonempty
  hlowerL : ∀ k, lower (opL k) (B.C k) Finset.univ (T k) (hT k) (β k) < B.bL k
  hupperL : ∀ k, B.bL k < upper (opL k) (B.C k) Finset.univ (T k) (hT k) (β k)
  hpL : ∀ k, B.pL k ≠ 0

section BiselActivated

variable {ι κ G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
  {B : Bisel ι κ G} {ξ : SmoothThreshold} {α : ℝ} {β : κ → ℝ}

/-- The almost binary parameter of the output channel `k` of a fully activated BiSE layer. -/
def Bisel.Activated.outParam (h : B.Activated ξ α β) (k : κ) : ℝ :=
  outputParam ξ (B.pL k) (lower (h.opL k) (B.C k) Finset.univ (h.T k) (h.hT k) (β k))
    (upper (h.opL k) (B.C k) Finset.univ (h.T k) (h.hT k) (β k)) (B.bL k)

/-- The outputs of the neurons feeding the LUI `k` are almost binary of parameter `β k`. -/
theorem Bisel.Activated.almostBinary_neurons (h : B.Activated ξ α β) (hα : 0 < α)
    {x : ι → G → ℝ} (hx : ∀ n, AlmostBinary α (x n)) (k : κ) (n : ι) :
    AlmostBinary (β k) (bise ξ (B.W n k) B.Ω (B.b n k) (B.p n k) (x n)) :=
  (almostBinary_bise ξ (h.op n k) hα (h.hSΩ n k) (h.hS n k) (h.hlower n k) (h.hupper n k)
    (h.hp n k) (hx n)).mono (h.hβle n k)

/-- Proposition 4.15: the output of a fully activated BiSE layer is almost binary, with the
explicit parameter `h.outParam k` on the channel `k`. -/
theorem Bisel.Activated.almostBinary_apply (h : B.Activated ξ α β) (hα : 0 < α)
    {x : ι → G → ℝ} (hx : ∀ n, AlmostBinary α (x n)) (k : κ) :
    AlmostBinary (h.outParam k) (B.apply ξ x k) :=
  almostBinary_lui ξ (h.opL k) (h.hβ k) (Finset.subset_univ _) (h.hT k) (h.hlowerL k)
    (h.hupperL k) (h.hpL k) (h.almostBinary_neurons hα hx k)

/-- The almost binary parameter of the output of a fully activated BiSE layer is positive. -/
theorem Bisel.Activated.outParam_pos (h : B.Activated ξ α β) (k : κ) : 0 < h.outParam k :=
  outputParam_pos ξ (h.hlowerL k) (h.hupperL k) (h.hpL k)

/-- With positive scaling factors, a fully activated BiSE layer computes, on each output
channel, a union or an intersection of dilations and erosions of the binarized inputs. -/
theorem Bisel.Activated.binarize_apply (h : B.Activated ξ α β) (hα : 0 < α)
    (hp : ∀ n k, 0 < B.p n k) (hpL : ∀ k, 0 < B.pL k) {x : ι → G → ℝ}
    (hx : ∀ n, AlmostBinary α (x n)) (k : κ) :
    binarize (B.apply ξ x k) =
      (h.opL k).combine (fun n => (h.op n k).apply (binarize (x n)) (h.S n k)) (h.T k) := by
  have h1 := binarize_lui ξ (h.opL k) (h.hβ k) (Finset.subset_univ _) (h.hT k)
    (h.hlowerL k).le (h.hupperL k) (hpL k) (h.almostBinary_neurons hα hx k)
  have h2 : (fun n => binarize (bise ξ (B.W n k) B.Ω (B.b n k) (B.p n k) (x n))) =
      fun n => (h.op n k).apply (binarize (x n)) (h.S n k) :=
    funext fun n => binarize_bise ξ (h.op n k) hα (h.hSΩ n k) (h.hS n k) (h.hlower n k).le
      (h.hupper n k) (hp n k) (hx n)
  rw [h2] at h1
  exact h1

/-- A fully activated BiSE layer maps parameter `α` to any parameter `γ` below all its output
parameters. -/
theorem Bisel.Activated.mapsAB (h : B.Activated ξ α β) (hα : 0 < α) {γ : ℝ}
    (hγ : ∀ k, γ ≤ h.outParam k) : MapsAB (B.apply ξ) α γ :=
  fun _ hx k => (h.almostBinary_apply hα hx k).mono (hγ k)

end BiselActivated

/-! ## The network -/

/-- A network (Definition 4.17) with layers of the same shape: the composition of the layers,
the first of the list being applied first. -/
def bimonn {ι E : Type*} : List ((ι → E → ℝ) → (ι → E → ℝ)) → (ι → E → ℝ) → (ι → E → ℝ)
  | [] => id
  | f :: fs => bimonn fs ∘ f

/-- Proposition 4.16: if the layer number `l` maps parameter `α l` to parameter `α (l + 1)`, the
network maps parameter `α 0` to parameter `α L`, where `L` is the number of layers. -/
theorem mapsAB_bimonn {ι E : Type*} (layers : List ((ι → E → ℝ) → (ι → E → ℝ))) (α : ℕ → ℝ)
    (h : ∀ (l : ℕ) (hl : l < layers.length), MapsAB layers[l] (α l) (α (l + 1))) :
    MapsAB (bimonn layers) (α 0) (α layers.length) := by
  induction layers generalizing α with
  | nil => exact fun x hx k => hx k
  | cons f fs ih =>
    have hf : MapsAB f (α 0) (α 1) := h 0 (by simp)
    have hfs := ih (fun l => α (l + 1)) fun l hl => h (l + 1) (by simpa using hl)
    exact hf.comp hfs

end Bimonn
