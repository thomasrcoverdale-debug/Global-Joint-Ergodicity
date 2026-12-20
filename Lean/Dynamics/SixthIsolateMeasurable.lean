import Dynamics.SixthIsolateDensity
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! # Measurable names from dominated rows
Measurability follows from the Borel inverse on the countable set of
scalar product tests. No jointly measurable Radon–Nikodym choice is required. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal
noncomputable section
namespace Dynamics.Joint.Strip.Labels.Names

variable {U Z H : Type} [MeasurableSpace U] [MeasurableSpace Z]
    {μ : Measure U} {ξ : Measure Z} {K : Kernel U Z} {I : U → Type}
    {lab : ∀ u, I u → Z}

open scoped InnerProductSpace
open TopologicalSpace
variable [SigmaFinite ξ] {P : Kernel Z Z} [IsMarkovKernel P]

theorem row_pairing {ν : Measure Z} [IsFiniteMeasure ν] (ac : ν ≪ ξ)
    {w : Lp ℂ 2 ξ} (hw : ∀ᵐ y ∂ξ, w y = ((ν.rnDeriv ξ y).toReal : ℂ)) (v : Lp ℂ 2 ξ) :
    ⟪w,v⟫_ℂ = ∫ y, v y ∂ν := by
  rw [L2.inner_def,← integral_rnDeriv_smul ac]
  refine integral_congr_ae ?_
  filter_upwards [hw] with y hy
  rw [RCLike.inner_apply,hy]
  simp [Complex.real_smul,mul_comm]

local instance : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
variable [MeasurableSpace.CountablyGenerated Z] [MeasurableSpace (Lp ℂ 2 ξ)] [BorelSpace (Lp ℂ 2 ξ)]

set_option maxHeartbeats 1200000 in
theorem measurable_rows {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (bound : ∀ᵐ z ∂ξ, P z ≤ c • ξ) :
    ∃ w : Z → Lp ℂ 2 ξ, Measurable w ∧
      ∀ᵐ z ∂ξ, (∀ᵐ y ∂ξ, w z y = (((P z).rnDeriv ξ y).toReal : ℂ)) ∧
        ∀ v : Lp ℂ 2 ξ, ⟪w z,v⟫_ℂ = ∫ y, v y ∂P z := by
  let d := denseSeq (Lp ℂ 2 ξ)
  let e : Lp ℂ 2 ξ → ℕ → ℂ := fun x n => ⟪x,d n⟫_ℂ
  have ce : Continuous e := continuous_pi fun n => continuous_id.inner continuous_const
  have inj : Function.Injective e := by
    intro x y he
    have eq : (fun v => ⟪x,v⟫_ℂ) = (fun v => ⟪y,v⟫_ℂ) :=
      (denseRange_denseSeq _).equalizer (continuous_const.inner continuous_id)
        (continuous_const.inner continuous_id) he
    exact ext_inner_right ℂ fun v => congrFun eq v
  obtain ⟨r,mr,hr⟩ := (ce.measurableEmbedding inj).exists_measurable_extend
    measurable_id (fun _ => inferInstance)
  let t := fun z n => ∫ y, d n y ∂P z
  have mt : Measurable t := measurable_pi_lambda _ fun n =>
    ((Lp.stronglyMeasurable (d n)).integral_kernel (κ := P)).measurable
  refine ⟨r ∘ t,mr.comp mt,?_⟩
  filter_upwards [bound] with z hz
  let a := density_mem hc hz
  let v := a.toLp _
  have ac := Measure.absolutelyContinuous_of_le_smul hz
  have ev : t z = e v := funext fun n => (row_pairing ac a.coeFn_toLp (d n)).symm
  have eq : (r ∘ t) z = v := by
    rw [Function.comp_apply, ev]
    exact congrFun hr v
  rw [eq]
  exact ⟨a.coeFn_toLp,row_pairing ac a.coeFn_toLp⟩

theorem from_domination [MeasurableSingletonClass Z] {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (bound : ∀ᵐ z ∂ξ, P z ≤ c • ξ) (stat : P ∘ₘ ξ = ξ)
    (law : K ∘ₘ μ = ξ) (rows : ∀ᵐ u ∂μ, K u = Measure.sum (fun i => Measure.dirac (lab u i))) :
    ∃ w : Z → Lp ℂ 2 ξ, Measurable w ∧
      (∀ᵐ z ∂ξ, ∀ v : Lp ℂ 2 ξ, ⟪w z,v⟫_ℂ = ∫ y, v y ∂P z) ∧
      ∃ h : Lp ℂ 2 ξ → ℝ, Continuous h ∧ ∀ᵐ u ∂μ,
        (∀ a, 0 < h (w (lab u a))) ∧ Summable (fun a => (h (w (lab u a))) ^ 2) ∧
        ∀ j, {i | w (lab u i) = w (lab u j)}.Finite ∧
          ∃ r > (0:ℝ), ∀ i, dist (w (lab u i)) (w (lab u j)) < r →
            w (lab u i) = w (lab u j) := by
  obtain ⟨w,mw,ew⟩ := measurable_rows hc bound
  have obs := readable id continuous_id w
    (bound.mono fun _ hz => Measure.absolutelyContinuous_of_le_smul hz)
    (ew.mono fun _ hz => hz.1)
  obtain ⟨h,mh,ae⟩ := coordinate (w := fun u i => w (lab u i)) stat law rows
    (ae_of_all _ fun _ _ => rfl) obs
  refine ⟨w,mw,ew.mono fun _ hz => hz.2,h,mh,?_⟩
  filter_upwards [ae] with u hu
  exact ⟨hu.1,hu.2,isolate _ h mh hu.1 hu.2⟩

end Dynamics.Joint.Strip.Labels.Names
