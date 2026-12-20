import Dynamics.AdvanceProjection
import Dynamics.NextFactorCommon
import Dynamics.NextFactorDensity
import Dynamics.NextFactorCode
import Mathlib.Analysis.Complex.Circle
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

/-! Code arbitrary representatives pointwise, including on null sets.
The radial embedding is measurable, invertible on its range, and
equivariant for every circle multiplier. -/
open MeasureTheory
noncomputable section
namespace Dynamics.JointRotation.Diagonal.Coding

abbrev Disk := Metric.closedBall (0:ℂ) 1

def compress (z : ℂ) : Disk :=
  ⟨z / Complex.ofReal (1 + ‖z‖), by
    rw [Metric.mem_closedBall,dist_zero_right,norm_div,Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (le_add_of_nonneg_left zero_le_one) (by positivity)⟩

def recover (z : Disk) : ℂ := (z:ℂ) / Complex.ofReal (1 - ‖(z:ℂ)‖)

theorem compress_meas : Measurable compress :=
  (measurable_id.div (measurable_const.add measurable_id.norm).complex_ofReal).subtype_mk

theorem recover_meas : Measurable recover :=
  measurable_subtype_coe.div (measurable_const.sub measurable_subtype_coe.norm).complex_ofReal

theorem recover_compress (z : ℂ) : recover (compress z) = z := by
  change z / Complex.ofReal (1 + ‖z‖) /
    Complex.ofReal (1 - ‖z / Complex.ofReal (1 + ‖z‖)‖) = z
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  have hr : 1 - ‖z‖ / (1 + ‖z‖) = (1 + ‖z‖)⁻¹ := by
    have hp : 0 < 1 + ‖z‖ := by positivity
    field_simp
  rw [hr,Complex.ofReal_inv]
  have ne : (Complex.ofReal (1 + ‖z‖)) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [div_inv_eq_mul,div_mul_cancel₀ _ ne]

theorem compress_mul (z : Circle) (c : ℂ) :
    (compress ((z:ℂ) * c) : ℂ) = (z:ℂ) * (compress c : ℂ) := by
  simp only [compress,norm_mul,Circle.norm_coe,one_mul,mul_div_assoc]

end Dynamics.JointRotation.Diagonal.Coding
end

/-! The common eigenfunction field has dense eigenfunction polynomials
for every individual transformation. No countable generation of the
ambient measurable space, or countability of the spectrum, is needed. -/

open MeasureTheory Filter
noncomputable section
namespace Dynamics.JointRotation.Diagonal
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 600000

variable {ι X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {U : ι → Equiv.Perm X} {T : Equiv.Perm X}

namespace Coding

abbrev Atom (μ : Measure X) (T : Equiv.Perm X) :=
  {a : X → Disk // Eigen μ T (fun x => (a x : ℂ))}

def obs (μ : Measure X) (T : Equiv.Perm X) (a : Atom μ T) := a.val

omit [IsProbabilityMeasure μ] in
theorem obs_meas (a : Atom μ T) : Measurable (obs μ T a) :=
  a.property.1.1.subtype_mk

/-- Each representative is recovered pointwise from a bounded coordinate
which is an eigenfunction for the chosen transformation. -/
theorem field_le (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (co : ∀ i j, Commute (U i) (U j)) (k : ι) :
    eigenField μ U ≤ supported (obs μ (U k)) := by
  refine iSup_le fun i => iSup_le fun z => iSup_le fun v => iSup_le fun hv => ?_
  let g (x : X) := compress (v x)
  have m : Measurable g := compress_meas.comp (Lp.stronglyMeasurable v).measurable
  have gm : Measurable fun x => (g x : ℂ) := measurable_subtype_coe.comp m
  have ge : ∀ᵐ x ∂μ, (g (U i x) : ℂ) = (z:ℂ) * (g x : ℂ) := by
    filter_upwards [hv] with x hx
    simp only [g,hx,compress_mul]
  have gb (x : X) : ‖(g x : ℂ)‖ ≤ 1 := by
    simpa only [dist_zero_right] using Metric.mem_closedBall.mp (g x).property
  let a : Atom μ (U k) :=
    ⟨g,⟨gm,1,zero_le_one,gb⟩,common_eigen (he i) (Pres.of_ergodic (he k) (hi k)) (co k i) gm ge⟩
  have hcoord : Measurable[supported (obs μ (U k))] g := coord (obs μ (U k)) a
  have hraw : Measurable[supported (obs μ (U k))] (⇑v) := by
    have e : (⇑v) = recover ∘ g := funext fun x => (recover_compress (v x)).symm
    rw [e]
    exact recover_meas.comp hcoord
  exact hraw.comap_le

omit [IsProbabilityMeasure μ] in
theorem separates (s : Set (Atom μ T)) :
    (pulled μ T (code (obs μ T) s)).SeparatesPoints := by
  intro x y hxy
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hxy
  let G : C(s → Disk,ℂ) := ⟨fun t => (t i : ℂ),continuous_subtype_val.comp (continuous_apply i)⟩
  exact ⟨_,⟨G,Poly.atom i.val.property,rfl⟩,mt Subtype.ext hi⟩

end Coding

open Coding

/-- L² approximation by finite sums of eigenfunctions of a single slot. -/
theorem poly_of_field (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (co : ∀ i j, Commute (U i) (U j)) (k : ι)
    {g : X → ℂ} (hg : Measurable[eigenField μ U] g) (h : MemLp g 2 μ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ w, Poly μ (U k) w ∧ (∫ x, ‖g x - w x‖ ^ 2 ∂μ) < ε := by
  obtain ⟨s,hs,H,mH,e⟩ := factors _ (hg.mono (field_le he hi co k) le_rfl)
  letI : Countable s := hs.to_subtype
  letI : CompactSpace Disk := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)

  let p := code (obs μ (U k)) s
  have mp : Measurable p := measurable_pi_lambda _ fun j => obs_meas j.val
  haveI : IsProbabilityMeasure (μ.map p) := isProbabilityMeasure_map mp.aemeasurable
  rw [e] at h ⊢
  exact pull_dense mp (Coding.separates s) mH h ε hε

/-- The unmodified conditional expectation of an L² function also admits
the approximation, without a pointwise bound on the original function. -/
theorem condExp_poly (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (co : ∀ i j, Commute (U i) (U j)) (k : ι) {f : X → ℂ} (hf : MemLp f 2 μ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ w, Poly μ (U k) w ∧ (∫ x, ‖(μ[f|eigenField μ U]) x - w x‖ ^ 2 ∂μ) < ε := by
  refine poly_of_field he hi co k stronglyMeasurable_condExp.measurable ?_ ε hε
  exact (memLp_congr_ae (hf.condExpL2_ae_eq_condExp (𝕜 := ℂ) (eigenField_le μ U))).mp (Lp.memLp _)

omit [IsProbabilityMeasure μ] in
theorem project_field (μ : Measure X) (U : ι → Equiv.Perm X) (f : X → ℂ) :
    Measurable[eigenField μ U] (project μ U f) := by
  have hm : Measurable[eigenField μ U] (μ[f|eigenField μ U]) := stronglyMeasurable_condExp.measurable
  letI : MeasurableSpace X := eigenField μ U
  exact Measurable.ite (measurableSet_le hm.norm measurable_const) hm measurable_const

/-- Apply the density theorem to the unit disk representative used in the
diagonal argument. -/
theorem project_poly (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (co : ∀ i j, Commute (U i) (U j)) (k : ι) (f : X → ℂ) (ε : ℝ) (hε : 0 < ε) :
    ∃ w, Poly μ (U k) w ∧ (∫ x, ‖project μ U f x - w x‖ ^ 2 ∂μ) < ε := by
  refine poly_of_field he hi co k (project_field μ U f) ?_ ε hε
  exact MemLp.of_bound (project_meas μ U f).aestronglyMeasurable 1 (ae_of_all μ (project_bound μ U f))

private theorem small_mean {g : X → ℂ} {ε : ℝ} (hε : 0 < ε)
    (hg : BM g) (h : (∫ x, ‖g x‖ ^ 2 ∂μ) < ε ^ 2) :
    (∫ x, ‖g x‖ ∂μ) < ε := by
  obtain ⟨hm,C,_,hb⟩ := hg
  have hl : MemLp g 2 μ := MemLp.of_bound hm.aestronglyMeasurable C (ae_of_all μ hb)
  have hi : Integrable (fun x => ‖g x‖ ^ 2) μ := hl.norm.integrable_sq
  have h' : (∫ x, (2 * ε) * ‖g x‖ ∂μ) ≤ (∫ x, ‖g x‖ ^ 2 + ε ^ 2 ∂μ) := by
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => by positivity)
      (hi.add (integrable_const _)) (ae_of_all _ fun x => ?_)
    change 2 * ε * ‖g x‖ ≤ ‖g x‖ ^ 2 + ε ^ 2
    nlinarith only [sq_nonneg (‖g x‖ - ε)]
  rw [integral_const_mul,integral_add hi (integrable_const _)] at h'
  simp [integral_const] at h'
  apply (mul_lt_mul_iff_of_pos_left (show 0 < 2 * ε by positivity)).mp
  linarith only [h,h']

theorem project_approx (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (co : ∀ i j, Commute (U i) (U j)) (k : ι) (f : X → ℂ) :
    Approx μ (U k) (project μ U f) := by
  have hm : BM (project μ U f) := ⟨project_meas μ U f,1,zero_le_one,project_bound μ U f⟩
  refine ⟨hm,fun ε hε => ?_⟩
  obtain ⟨w,hw,h⟩ := project_poly he hi co k f (ε ^ 2) (sq_pos_of_pos hε)
  exact ⟨w,hw,small_mean hε (hm.sub hw.bm) h⟩

end Dynamics.JointRotation.Diagonal
