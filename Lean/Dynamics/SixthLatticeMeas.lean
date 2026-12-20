import Dynamics.SixthLatticeWitness
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-! # Translated pure observables are measurable over the common eigenfunction field -/
open MeasureTheory Filter Topology Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Single
open Diagonal
variable {ι X : Type} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X}
set_option maxHeartbeats 900000

theorem poly_translated {i : ι} (hu : Pres μ (U i)) {f : X → ℂ}
    (hf : Poly μ (U i) f) (n : ℤ) :
    AEStronglyMeasurable[eigenField μ U] (fun x => f ((U i ^ n) x)) μ := by
  induction hf with
  | @atom g h =>
    obtain ⟨⟨me,C,_,b⟩,z,hz⟩ := h
    have lp : MemLp g 2 μ := MemLp.of_bound (f := g) me.aestronglyMeasurable C (ae_of_all μ b)
    have e : ∀ᵐ x ∂μ, lp.toLp g (U i x) = (z:ℂ) * lp.toLp g x := by
      have mp : MeasurePreserving (U i) μ μ := by simpa using hu 1
      filter_upwards [lp.coeFn_toLp,mp.quasiMeasurePreserving.ae lp.coeFn_toLp,hz 1] with x hx hy eq
      rw [hy,hx]
      simpa using eq
    have hg : AEStronglyMeasurable[eigenField μ U] g μ := (eigen_meas (U := U) i z _ e).congr lp.coeFn_toLp
    exact ((show AEStronglyMeasurable[eigenField μ U] (fun _ : X => (z:ℂ)^n) μ from aestronglyMeasurable_const).mul hg).congr (EventuallyEq.symm (hz n))
  | add _ _ a b => exact a.add b

theorem pure_translated {i : ι} (hu : Pres μ (U i)) {f : X → ℂ}
    (hf : Approx μ (U i) f) (n : ℤ) :
    AEStronglyMeasurable[eigenField μ U] (fun x => f ((U i ^ n) x)) μ := by
  choose w hw dist using fun k : ℕ => hf.2 (1 / ((k:ℝ) + 1)) (by positivity)
  have conv : Tendsto (fun k => ∫ x, ‖w k x - f x‖ ∂μ) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => integral_nonneg (fun _ => norm_nonneg _)) (fun k => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [norm_sub_rev] using (dist k).le
  have lp : Tendsto (fun k => eLpNorm (w k - f) 1 μ) atTop (𝓝 0) := by
    have e k : eLpNorm (w k - f) 1 μ = ENNReal.ofReal (∫ x, ‖w k x - f x‖ ∂μ) := by
      rw [eLpNorm_one_eq_lintegral_enorm]
      exact (ofReal_integral_norm_eq_lintegral_enorm ((hw k).bm.sub hf.1).int).symm
    simp_rw [e]
    simpa using (ENNReal.continuous_ofReal.tendsto _).comp conv
  obtain ⟨r,_,ae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero
    (fun k => (hw k).bm.1.aestronglyMeasurable) hf.1.1.aestronglyMeasurable lp).exists_seq_tendsto_ae
  have m (k) := poly_translated (U := U) hu (hw (r k)) n
  let v := fun k => (m k).mk _
  have mv : ∀ k, StronglyMeasurable[eigenField μ U] (v k) :=
    fun k => (m k).stronglyMeasurable_mk
  have ml : StronglyMeasurable[eigenField μ U] (fun x => limUnder atTop (fun k => v k x)) := by
    letI : MeasurableSpace X := eigenField μ U
    exact StronglyMeasurable.limUnder (l := atTop) mv
  refine ⟨_,ml,?_⟩
  filter_upwards [(hu n).quasiMeasurePreserving.ae ae,ae_all_iff.mpr fun k => (m k).ae_eq_mk]
    with x hx he
  exact (hx.congr he).limUnder_eq.symm

end Dynamics.JointRotation.Join.Single
