/-
Copyright (c) 2026 Théodore Aouad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Théodore Aouad
-/
module

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Bimonn.ActivatedSet
public import Bimonn.SimplexVolume

/-!
# The measure of the activated parameters

Proposition 5.2 of the manuscript (chapter 5, section 5.1.2, label
`prop:measure-activated-sets`): the Lebesgue measure of the set of activated parameters `(W, b)`
of a neuron whose weights lie in the unit cube.

The sets are the closed sets (both activation inequalities large) at `α = 1/2`, with the support
equal to the whole index type. For a structuring element `S` and an operation `⋄`, the measure of
the activated set is `|S|! / (n + 1)!` where `n` is the number of weights; the measure of the
union over all nonempty structuring elements is `1/(n+1) * ∑_{j < n} 1/j!`.

The written proof says that the sets for two different structuring elements are disjoint. They
are not, since all of them contain `(0, 0)` (`zero_mem_activatedCube`); they only have a null
intersection (`volume_inter_activatedCube`), which is all that the computation of the measure of
the union needs.

## Main results

* `mem_activatedCube_dil`, `mem_activatedCube_ero`: explicit description of the sets.
* `volume_activatedCube`, `volume_activatedCube_beta`: the measure of one set.
* `volume_inter_activatedCube`: two different structuring elements give a null intersection.
* `volume_activatedCubeAll`, `volume_activatedCubeAll_eq`: the measure of the union.

## Numbering

Statement numbers are those of the defended manuscript (final PDF, July 2024). The corrected
source of the manuscript (December 2026) inserts one proposition and four remarks in chapter 4:
see the section "Numbering" of the README for the correspondence.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace Bimonn

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Activated parameters (closed version, binary case `α = 1/2`, support = all of `ι`) whose
weights lie in the unit cube. -/
def activatedCube (op : Op) (S : Finset ι) (hS : S.Nonempty) : Set ((ι → ℝ) × ℝ) :=
  activatedSet op Finset.univ S hS (1 / 2) ∩ {p | ∀ i, 0 ≤ p.1 i ∧ p.1 i ≤ 1}

private theorem lowerDil_cube {W : ι → ℝ} (S : Finset ι) (hW : ∀ i, 0 ≤ W i) :
    lowerDil W Finset.univ S (1 / 2) = ∑ i ∈ Sᶜ, W i := by
  unfold lowerDil
  rw [sub_self, zero_mul, add_zero, Finset.compl_eq_univ_sdiff]
  exact Finset.sum_congr rfl fun k _ => max_eq_left (hW k)

omit [DecidableEq ι] in
private theorem upperDil_cube {W : ι → ℝ} (S : Finset ι) (hS : S.Nonempty)
    (hW : ∀ i, 0 ≤ W i) : upperDil W Finset.univ S hS (1 / 2) = S.inf' hS W := by
  unfold upperDil
  rw [Finset.sum_eq_zero fun k _ => min_eq_right (hW k)]
  ring

/-- The dilation set, written with the linear constraints of the manuscript:
`∑_{k ∉ S} W k ≤ b ≤ W s` for every `s ∈ S`, weights in `[0, 1]`. -/
theorem mem_activatedCube_dil {S : Finset ι} {hS : S.Nonempty} {p : (ι → ℝ) × ℝ} :
    p ∈ activatedCube Op.dil S hS ↔
      (∀ i, 0 ≤ p.1 i ∧ p.1 i ≤ 1) ∧ ∑ i ∈ Sᶜ, p.1 i ≤ p.2 ∧ ∀ s ∈ S, p.2 ≤ p.1 s := by
  constructor
  · rintro ⟨⟨h1, h2⟩, hc⟩
    have hW : ∀ i, 0 ≤ p.1 i := fun i => (hc i).1
    simp only [lower, upper] at h1 h2
    rw [lowerDil_cube S hW] at h1
    rw [upperDil_cube S hS hW, Finset.le_inf'_iff] at h2
    exact ⟨hc, h1, h2⟩
  · rintro ⟨hc, h1, h2⟩
    have hW : ∀ i, 0 ≤ p.1 i := fun i => (hc i).1
    refine ⟨⟨?_, ?_⟩, hc⟩
    · simp only [lower]
      rw [lowerDil_cube S hW]
      exact h1
    · simp only [upper]
      rw [upperDil_cube S hS hW, Finset.le_inf'_iff]
      exact h2

/-- The erosion set is the dilation set at the dual bias `∑ W - b`. -/
theorem mem_activatedCube_ero {S : Finset ι} {hS : S.Nonempty} {p : (ι → ℝ) × ℝ} :
    p ∈ activatedCube Op.ero S hS ↔ (p.1, ∑ i, p.1 i - p.2) ∈ activatedCube Op.dil S hS := by
  unfold activatedCube
  rw [Set.mem_inter_iff, Set.mem_inter_iff]
  exact and_congr (mem_activatedSet_ero_iff p.1 p.2 Finset.univ S hS (1 / 2)) Iff.rfl

/-- The zero weights with the zero bias belong to every set: the sets for two structuring
elements are never disjoint, contrary to what the written proof says. -/
theorem zero_mem_activatedCube (op : Op) (S : Finset ι) (hS : S.Nonempty) :
    ((0 : ι → ℝ), (0 : ℝ)) ∈ activatedCube op S hS := by
  cases op with
  | dil =>
    rw [mem_activatedCube_dil]
    exact ⟨fun i => by simp, by simp, fun s _ => by simp⟩
  | ero =>
    rw [mem_activatedCube_ero, mem_activatedCube_dil]
    exact ⟨fun i => by simp, by simp, fun s _ => by simp⟩

/-- Remark 5.1: for the dilation, the bias lies in `[0, 1]`. -/
theorem bias_mem_Icc_of_mem_activatedCube_dil {S : Finset ι} {hS : S.Nonempty}
    {p : (ι → ℝ) × ℝ} (h : p ∈ activatedCube Op.dil S hS) : 0 ≤ p.2 ∧ p.2 ≤ 1 := by
  obtain ⟨hc, h1, h2⟩ := mem_activatedCube_dil.1 h
  obtain ⟨s, hs⟩ := hS
  exact ⟨(Finset.sum_nonneg fun i _ => (hc i).1).trans h1, (h2 s hs).trans (hc s).2⟩

/-- Remark 5.2: for the erosion, the bias lies in `[0, |Ω|]` (large inequalities: the bias `0`
is reached at the zero weights). -/
theorem bias_mem_Icc_of_mem_activatedCube_ero {S : Finset ι} {hS : S.Nonempty}
    {p : (ι → ℝ) × ℝ} (h : p ∈ activatedCube Op.ero S hS) :
    0 ≤ p.2 ∧ p.2 ≤ Fintype.card ι := by
  obtain ⟨hc, h1, h2⟩ := mem_activatedCube_dil.1 (mem_activatedCube_ero.1 h)
  obtain ⟨s, hs⟩ := hS
  have hsplit : ∑ i ∈ Sᶜ, p.1 i + ∑ i ∈ S, p.1 i = ∑ i, p.1 i := Finset.sum_compl_add_sum S p.1
  have hle : p.1 s ≤ ∑ i ∈ S, p.1 i :=
    Finset.single_le_sum (f := p.1) (fun i _ => (hc i).1) hs
  have hcard : ∑ i ∈ S, p.1 i ≤ (S.card : ℝ) := by
    have := Finset.sum_le_card_nsmul S p.1 1 fun i _ => (hc i).2
    simpa using this
  have hSc : (S.card : ℝ) ≤ Fintype.card ι := by exact_mod_cast Finset.card_le_univ S
  have h0 : 0 ≤ ∑ i ∈ Sᶜ, p.1 i := Finset.sum_nonneg fun i _ => (hc i).1
  have hb := h2 s hs
  dsimp only at hb
  constructor <;> linarith

/-- The sets are closed, hence measurable. -/
theorem measurableSet_activatedCube (op : Op) (S : Finset ι) (hS : S.Nonempty) :
    MeasurableSet (activatedCube op S hS) := by
  have hcl : IsClosed {p : (ι → ℝ) × ℝ | ∀ i, 0 ≤ p.1 i ∧ p.1 i ≤ 1} := by
    simp only [Set.ofPred_forall, Set.ofPred_and]
    refine isClosed_iInter fun i => (isClosed_le continuous_const ?_).inter
      (isClosed_le ?_ continuous_const)
    · exact (continuous_apply i).comp continuous_fst
    · exact (continuous_apply i).comp continuous_fst
  exact ((isClosed_activatedSet op Finset.univ S hS (1 / 2)).inter hcl).measurableSet

/-! ## The slices at a fixed bias -/

private theorem card_compl_subtype (S : Finset ι) :
    Fintype.card {i // i ∉ S} = Fintype.card ι - S.card := by
  rw [Fintype.card_subtype_compl, Fintype.card_coe]

/-- The slice at bias `b ∈ [0, 1]` is the preimage of a product of a box and a simplex by the
splitting of the coordinates along `S`. -/
private theorem slice_eq (S : Finset ι) (hS : S.Nonempty) {b : ℝ} (hb : 0 ≤ b ∧ b ≤ 1) :
    (fun W : ι → ℝ => (W, b)) ⁻¹' activatedCube Op.dil S hS =
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) (fun i => i ∈ S)) ⁻¹'
        (Set.Icc (fun _ : {i // i ∈ S} => b) (fun _ => 1) ×ˢ
          cornerSimplex {i // i ∉ S} b) := by
  ext W
  simp only [Set.mem_preimage, mem_activatedCube_dil]
  have hsum : ∑ i ∈ Sᶜ, W i = ∑ i : {i // i ∉ S}, W i := by
    refine Finset.sum_subtype Sᶜ (fun i => ?_) W
    simp
  change _ ↔ ((fun i : {i // i ∈ S} => W i), (fun i : {i // i ∉ S} => W i)) ∈ _
  simp only [Set.mem_prod, Set.mem_Icc, Pi.le_def, cornerSimplex, Set.mem_ofPred_eq]
  rw [← hsum]
  constructor
  · rintro ⟨hc, h1, h2⟩
    refine ⟨⟨fun i => h2 i.val i.property, fun i => (hc i.val).2⟩, fun i => (hc i.val).1,
      h1⟩
  · rintro ⟨⟨h2, h3⟩, h4, h1⟩
    have hnot : ∀ i, i ∉ S → W i ≤ 1 := by
      intro i hi
      have : W i ≤ ∑ j ∈ Sᶜ, W j :=
        Finset.single_le_sum (f := W) (fun j hj => h4 ⟨j, by simpa using hj⟩) (by simpa using hi)
      linarith [hb.2]
    refine ⟨fun i => ?_, h1, fun s hs => h2 ⟨s, hs⟩⟩
    by_cases hi : i ∈ S
    · exact ⟨hb.1.trans (h2 ⟨i, hi⟩), h3 ⟨i, hi⟩⟩
    · exact ⟨h4 ⟨i, hi⟩, hnot i hi⟩

private theorem volume_slice (S : Finset ι) (hS : S.Nonempty) {b : ℝ} (hb : 0 ≤ b ∧ b ≤ 1) :
    volume ((fun W : ι → ℝ => (W, b)) ⁻¹' activatedCube Op.dil S hS) =
      ENNReal.ofReal ((1 - b) ^ S.card) *
        ENNReal.ofReal (b ^ (Fintype.card ι - S.card) / (Fintype.card ι - S.card).factorial) := by
  rw [slice_eq S hS hb,
    (volume_preserving_piEquivPiSubtypeProd (fun _ : ι => ℝ)
      (fun i => i ∈ S)).measure_preimage_equiv,
    Measure.volume_eq_prod, Measure.prod_prod,
    @Real.volume_Icc_pi _ (Subtype.fintype fun i => i ∈ S),
    volume_cornerSimplex _ hb.1, card_compl_subtype]
  simp only [Finset.prod_const, Finset.card_univ, ENNReal.ofReal_pow (sub_nonneg.2 hb.2)]
  rw [Fintype.card_subtype]
  simp

/-- The dilation case of Proposition 5.2, with the beta integral. -/
private theorem volume_dil (S : Finset ι) (hS : S.Nonempty) :
    volume (activatedCube Op.dil S hS) =
      ENNReal.ofReal (betaInt (Fintype.card ι - S.card) S.card /
        (Fintype.card ι - S.card).factorial) := by
  set k := Fintype.card ι - S.card with hk
  set m := S.card with hm
  have hmeas := measurableSet_activatedCube Op.dil S hS
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm hmeas]
  have hslice : ∀ b : ℝ, volume ((fun W : ι → ℝ => (W, b)) ⁻¹' activatedCube Op.dil S hS) =
      Set.indicator (Set.Icc (0 : ℝ) 1)
        (fun b => ENNReal.ofReal ((1 - b) ^ m * (b ^ k / k.factorial))) b := by
    intro b
    by_cases hb : b ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hb, volume_slice S hS hb, ← ENNReal.ofReal_mul]
      exact pow_nonneg (sub_nonneg.2 hb.2) _
    · rw [Set.indicator_of_notMem hb]
      have : (fun W : ι → ℝ => (W, b)) ⁻¹' activatedCube Op.dil S hS = ∅ := by
        ext W
        simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        exact fun h => hb (bias_mem_Icc_of_mem_activatedCube_dil h)
      rw [this]; simp
  simp_rw [hslice]
  rw [lintegral_indicator measurableSet_Icc, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
    ← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    rw [← intervalIntegral.integral_of_le zero_le_one, betaInt, ← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun t _ => ?_
    ring
  · exact (Continuous.integrableOn_Ioc (by fun_prop))
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have h1 : 0 ≤ 1 - t := by linarith [ht.2]
    have h2 : 0 < t := ht.1
    positivity

omit [DecidableEq ι] in
/-- The duality `(W, b) ↦ (W, ∑ W - b)` preserves the Lebesgue measure. -/
private theorem measurePreserving_flip :
    MeasurePreserving (fun p : (ι → ℝ) × ℝ => (p.1, ∑ i, p.1 i - p.2)) volume volume := by
  rw [Measure.volume_eq_prod]
  exact (MeasurePreserving.id (volume : Measure (ι → ℝ))).skew_product
    (g := fun W b => ∑ i, W i - b)
    (by fun_prop)
    (Filter.Eventually.of_forall fun W =>
      (Measure.measurePreserving_sub_left (volume : Measure ℝ) (∑ i, W i)).map_eq)

private theorem activatedCube_ero_eq (S : Finset ι) (hS : S.Nonempty) :
    activatedCube Op.ero S hS =
      (fun p : (ι → ℝ) × ℝ => (p.1, ∑ i, p.1 i - p.2)) ⁻¹' activatedCube Op.dil S hS := by
  ext p
  exact mem_activatedCube_ero

private theorem volume_ero_eq (S : Finset ι) (hS : S.Nonempty) :
    volume (activatedCube Op.ero S hS) = volume (activatedCube Op.dil S hS) := by
  rw [activatedCube_ero_eq]
  exact measurePreserving_flip.measure_preimage
    (measurableSet_activatedCube Op.dil S hS).nullMeasurableSet

private theorem volume_eq_dil (op : Op) (S : Finset ι) (hS : S.Nonempty) :
    volume (activatedCube op S hS) = volume (activatedCube Op.dil S hS) := by
  cases op with
  | dil => rfl
  | ero => exact volume_ero_eq S hS

/-- Proposition 5.2, first formula, in closed form: the measure is `|S|! / (|Ω| + 1)!`, for the
dilation and for the erosion. -/
theorem volume_activatedCube (op : Op) (S : Finset ι) (hS : S.Nonempty) :
    volume (activatedCube op S hS) =
      ENNReal.ofReal ((S.card.factorial : ℝ) / (Fintype.card ι + 1).factorial) := by
  rw [volume_eq_dil, volume_dil]
  congr 1
  have hle : S.card ≤ Fintype.card ι := Finset.card_le_univ S
  rw [betaInt_eq, show Fintype.card ι - S.card + S.card + 1 = Fintype.card ι + 1 by omega]
  have : ((Fintype.card ι - S.card).factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-- Proposition 5.2, first formula, as printed:
`1 / |Ω \ S|! * B(|S| + 1, |Ω \ S| + 1)`. -/
theorem volume_activatedCube_beta (op : Op) (S : Finset ι) (hS : S.Nonempty) :
    volume (activatedCube op S hS) =
      ENNReal.ofReal (1 / ((Fintype.card ι - S.card).factorial : ℝ) *
        betaInt S.card (Fintype.card ι - S.card)) := by
  rw [volume_eq_dil, volume_dil]
  congr 1
  rw [betaInt_comm]
  ring

omit [DecidableEq ι] in
private theorem volume_graph (s : ι) :
    volume {p : (ι → ℝ) × ℝ | p.2 = p.1 s} = 0 := by
  have hm : MeasurableSet {p : (ι → ℝ) × ℝ | p.2 = p.1 s} :=
    measurableSet_eq_fun measurable_snd ((measurable_pi_apply s).comp measurable_fst)
  rw [Measure.volume_eq_prod, Measure.prod_apply hm]
  have : ∀ W : ι → ℝ, volume (Prod.mk W ⁻¹' {p : (ι → ℝ) × ℝ | p.2 = p.1 s}) = 0 := by
    intro W
    have : Prod.mk W ⁻¹' {p : (ι → ℝ) × ℝ | p.2 = p.1 s} = {W s} := by
      ext b; simp
    rw [this]
    exact Real.volume_singleton
  simp

private theorem inter_dil_subset {S T : Finset ι} {hS : S.Nonempty} {hT : T.Nonempty} {s : ι}
    (hs : s ∈ S) (hsT : s ∉ T) :
    activatedCube Op.dil S hS ∩ activatedCube Op.dil T hT ⊆
      {p : (ι → ℝ) × ℝ | p.2 = p.1 s} := by
  rintro p ⟨hp, hq⟩
  obtain ⟨hc, -, h2⟩ := mem_activatedCube_dil.1 hp
  obtain ⟨-, h1', -⟩ := mem_activatedCube_dil.1 hq
  have h3 : p.1 s ≤ ∑ i ∈ Tᶜ, p.1 i :=
    Finset.single_le_sum (f := p.1) (fun i _ => (hc i).1) (by simpa using hsT)
  exact le_antisymm (h2 s hs) (by linarith)

private theorem volume_inter_dil {S T : Finset ι} (hS : S.Nonempty) (hT : T.Nonempty)
    (h : S ≠ T) :
    volume (activatedCube Op.dil S hS ∩ activatedCube Op.dil T hT) = 0 := by
  by_cases hST : ∃ s ∈ S, s ∉ T
  · obtain ⟨s, hs, hsT⟩ := hST
    exact measure_mono_null (inter_dil_subset hs hsT) (volume_graph s)
  · push Not at hST
    have hss : T ⊆ S → False := fun hTS => h (Finset.Subset.antisymm hST hTS)
    have : ∃ s ∈ T, s ∉ S := by
      by_contra hcon
      push Not at hcon
      exact hss hcon
    obtain ⟨s, hs, hsS⟩ := this
    rw [Set.inter_comm]
    exact measure_mono_null (inter_dil_subset hs hsS) (volume_graph s)

/-- Two different structuring elements: the intersection is not empty (it contains `(0, 0)`)
but it has measure zero. -/
theorem volume_inter_activatedCube (op : Op) {S T : Finset ι} (hS : S.Nonempty)
    (hT : T.Nonempty) (h : S ≠ T) :
    volume (activatedCube op S hS ∩ activatedCube op T hT) = 0 := by
  cases op with
  | dil => exact volume_inter_dil hS hT h
  | ero =>
    rw [activatedCube_ero_eq, activatedCube_ero_eq, ← Set.preimage_inter,
      measurePreserving_flip.measure_preimage
        ((measurableSet_activatedCube Op.dil S hS).inter
          (measurableSet_activatedCube Op.dil T hT)).nullMeasurableSet]
    exact volume_inter_dil hS hT h

/-- All activated parameters with weights in the unit cube, for a given operation. -/
def activatedCubeAll (ι : Type*) [Fintype ι] [DecidableEq ι] (op : Op) : Set ((ι → ℝ) × ℝ) :=
  ⋃ (S : Finset ι) (hS : S.Nonempty), activatedCube op S hS

private theorem activatedCubeAll_eq (ι : Type*) [Fintype ι] [DecidableEq ι] (op : Op) :
    activatedCubeAll ι op =
      ⋃ S : {S : Finset ι // S.Nonempty}, activatedCube op S.val S.property := by
  ext p
  simp [activatedCubeAll]

/-- The measure of the union, as a sum over the subsets, before grouping by cardinality. -/
private theorem volume_all_sum (ι : Type*) [Fintype ι] [DecidableEq ι] (op : Op) :
    volume (activatedCubeAll ι op) =
      ENNReal.ofReal (∑ S : Finset ι, if S.Nonempty then
        (S.card.factorial : ℝ) / (Fintype.card ι + 1).factorial else 0) := by
  rw [activatedCubeAll_eq, measure_iUnion₀]
  · rw [tsum_fintype]
    simp_rw [volume_activatedCube]
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
    refine congrArg ENNReal.ofReal ?_
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype (s := Finset.univ.filter Finset.Nonempty) (p := Finset.Nonempty)
      (fun S => by simp)
      (fun S : Finset ι => (S.card.factorial : ℝ) / (Fintype.card ι + 1).factorial)).symm
  · intro S T hne
    exact volume_inter_activatedCube op S.property T.property fun h => hne (Subtype.ext h)
  · intro S
    exact (measurableSet_activatedCube op S.val S.property).nullMeasurableSet

private theorem sum_by_card (ι : Type*) [Fintype ι] :
    (∑ S : Finset ι, if S.Nonempty then
        (S.card.factorial : ℝ) / (Fintype.card ι + 1).factorial else 0) =
      ∑ k ∈ Finset.Icc 1 (Fintype.card ι),
        ((Fintype.card ι).choose k : ℝ) / ((Fintype.card ι - k).factorial : ℝ) *
          betaInt k (Fintype.card ι - k) := by
  set n := Fintype.card ι with hn
  set F : ℕ → ℝ := fun m => if m = 0 then 0 else (m.factorial : ℝ) / (n + 1).factorial with hF
  have h1 : ∀ S : Finset ι, (if S.Nonempty then
      (S.card.factorial : ℝ) / (n + 1).factorial else 0) = F S.card := by
    intro S
    by_cases h : S.Nonempty
    · have : S.card ≠ 0 := (Finset.card_pos.2 h).ne'
      simp [hF, h, this]
    · rw [Finset.not_nonempty_iff_eq_empty] at h
      subst h
      simp [hF]
  simp_rw [h1]
  have h2 := Finset.sum_powerset_apply_card F (x := (Finset.univ : Finset ι))
  rw [Finset.powerset_univ, Finset.card_univ, ← hn] at h2
  rw [h2, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
  have h3 : Finset.Icc 1 n = Finset.Ico 1 (n + 1) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [h3]
  have hF0 : F 0 = 0 := by simp [hF]
  rw [hF0, smul_zero, zero_add]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_Ico] at hk
  have hk0 : k ≠ 0 := by omega
  have hFk : F k = (k.factorial : ℝ) / (n + 1).factorial := by simp [hF, hk0]
  rw [hFk, betaInt_eq, show k + (n - k) + 1 = n + 1 by omega, nsmul_eq_mul]
  have : ((n - k).factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-- Proposition 5.2, second formula, as printed:
`∑_{k=1}^{n} C(n, k) / (n - k)! * B(k + 1, n - k + 1)`. -/
theorem volume_activatedCubeAll (ι : Type*) [Fintype ι] [DecidableEq ι] (op : Op) :
    volume (activatedCubeAll ι op) =
      ENNReal.ofReal (∑ k ∈ Finset.Icc 1 (Fintype.card ι),
        ((Fintype.card ι).choose k : ℝ) / ((Fintype.card ι - k).factorial : ℝ) *
          betaInt k (Fintype.card ι - k)) := by
  rw [volume_all_sum, sum_by_card]

/-- Proposition 5.2, second formula, in closed form: `1 / (n + 1) * ∑_{j < n} 1 / j!`. -/
theorem volume_activatedCubeAll_eq (ι : Type*) [Fintype ι] [DecidableEq ι] (op : Op) :
    volume (activatedCubeAll ι op) =
      ENNReal.ofReal (1 / ((Fintype.card ι : ℝ) + 1) *
        ∑ j ∈ Finset.range (Fintype.card ι), 1 / (j.factorial : ℝ)) := by
  rw [volume_activatedCubeAll]
  congr 1
  set n := Fintype.card ι with hn
  have h1 : ∀ k ∈ Finset.Icc 1 n,
      ((n.choose k : ℝ) / ((n - k).factorial : ℝ) * betaInt k (n - k)) =
        1 / ((n : ℝ) + 1) * (1 / ((n - k).factorial : ℝ)) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hc := Nat.choose_mul_factorial_mul_factorial (show k ≤ n by omega)
    have hc' : (n.choose k : ℝ) * k.factorial * (n - k).factorial = n.factorial := by
      exact_mod_cast hc
    rw [betaInt_eq, show k + (n - k) + 1 = n + 1 by omega, Nat.factorial_succ]
    push_cast
    have h2 : ((n - k).factorial : ℝ) ≠ 0 := by positivity
    have h3 : (n.factorial : ℝ) ≠ 0 := by positivity
    have h4 : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    rw [← hc']
    ring
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
  congr 1
  refine Finset.sum_nbij' (fun k => n - k) (fun j => n - j) ?_ ?_ ?_ ?_ ?_
  · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
  · intro j hj; simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega
  · intro k hk; simp only [Finset.mem_Icc] at hk; omega
  · intro j hj; simp only [Finset.mem_range] at hj; omega
  · intro k _; rfl

end Bimonn
