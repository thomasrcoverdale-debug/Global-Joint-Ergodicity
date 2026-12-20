import Dynamics.FifthJointCells
import Dynamics.FifthKernelExtension
import Dynamics.FifthTransportExtract

/-! # Nonzero signal on the enlarged conditional laws
Unlike the projected product statement on the earlier path, these
proper marginals are products of the entire enlarged states. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Classical ComplexConjugate
namespace Dynamics.JointRotation.Join.Obstruction
open Ordered Saturation.Inverse.Ordered Saturation.Inverse.Relative Plane Plane.Shared
set_option maxHeartbeats 1250000
set_option synthInstance.maxSize 1536
variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}
  {o : Obstruction μ U ρ} [CompactSpace (Metric.closedBall (0:ℂ) o.R)]
  (A : Data μ U ρ (encode U o.hb) o.u o.s) (B : Obj A.layout)
  {f : Slots ι → Model U o.R → ℂ}

def liftedTest (f : Slots ι → Model U o.R → ℂ) (j : o.s) (y : (B.val.base.L 0).X) :=
  f j.val (A.originalZero B y)

def response (f : Slots ι → Model U o.R → ℂ) (x : (B.val.base.L 1).X) : ℂ :=
  ∫ y, ∏ j : o.s, liftedTest A B f j (y j) ∂joint B 0 x

theorem Marked.lifted_bm (h : o.Marked o.index f) (j : o.s) : BM (liftedTest A B f j) :=
  ⟨(h.measurable j.val).comp (A.originalZero_pres B).measurable,
    1,zero_le_one,fun _ => h.bounded j.val _⟩

theorem Marked.response_integral (h : o.Marked o.index f) :
    (∫ y, o.test y ∂o.ν) = 2 * ∫ x, response A B f x ∂(B.val.base.L 1).μ := by
  let F := fun y : ↥o.s → (B.val.base.L 0).X => ∏ j, liftedTest A B f j (y j)
  have mf : Measurable F := univ.measurable_prod fun j _ =>
    (h.lifted_bm A B j).1.comp (measurable_pi_apply j)
  have e (x) : F (slots B 0 x) = ∏ j ∈ o.s, f j (o.signalView A B x j) := by
    simp only [F,← prod_coe_sort o.s,signalView_local,liftedTest,slots]
  have integr : Integrable (F ∘ slots B 0) (B.val.base.L 1).μ := by
    refine (integrable_const (1:ℝ)).mono' (mf.comp (slots_meas B 0)).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Function.comp_apply,e,norm_prod]
    exact prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => h.bounded _ _
  rw [h.signal,← o.signal_product A B f h.measurable]
  congr 1
  simp_rw [← e]
  have ce := condExp_ae_eq_integral_condExpKernel (B.val.base.L 1).sub integr
  refine (integral_condExp (B.val.base.L 1).sub).symm.trans
    (integral_congr_ae (ce.trans ?_))
  filter_upwards with x
  change _ = ∫ y, F y ∂joint B 0 x
  rw [joint_map,integral_map (slots_meas B 0).aemeasurable mf.aestronglyMeasurable]
  rfl

theorem Marked.response_positive (h : o.Marked o.index f) :
    ∃ᶠ x in ae (B.val.base.L 1).μ, response A B f x ≠ 0 := by
  by_contra hz
  have ez : response A B f =ᵐ[(B.val.base.L 1).μ] 0 := by
    simpa only [not_frequently,not_ne_iff] using hz
  apply o.test_nonzero
  rw [h.response_integral A B,integral_eq_zero_of_ae ez,mul_zero]

def markedSlot (o : Obstruction μ U ρ) : o.s := ⟨o.i,o.active⟩

theorem Marked.conditional_center (h : o.Marked o.index f)
    (gen : A.gen = modelTime U o.R o.index) :
    ∀ᵐ x ∂(B.val.base.L 1).μ, (∫ y, liftedTest A B f o.markedSlot y
      ∂localCell B 0 o.markedSlot x) = 0 := by
  haveI : IsProbabilityMeasure (μ.map (encode U o.hb)) := isProbabilityMeasure_map o.hc.aemeasurable
  have bm : BM (f o.i) := ⟨h.measurable _,1,zero_le_one,h.bounded _⟩
  have ce := condExp_ae_eq_integral_condExpKernel
    (distalField_le (μ.map (encode U o.hb)) (modelTime U o.R o.index))
    (bm.int (μ := μ.map (encode U o.hb)))
  have cent := ce.symm.trans h.centered
  have orig := A.originalZero_kernel B
  rw [gen] at orig
  suffices hzero : ∀ᵐ y ∂(B.val.base.L 0).μ, (∫ z, f o.i (A.originalZero B z)
      ∂condExpKernel (B.val.base.L 0).μ (B.val.base.L 0).H y) = 0 by
    exact (B.val.base.preserve (A.layout.last 0 o.i)).quasiMeasurePreserving.ae hzero
  filter_upwards [orig,(A.originalZero_pres B).quasiMeasurePreserving.ae cent] with y hy cy
  rw [← integral_map hy.measurable.aemeasurable (h.measurable o.i).aestronglyMeasurable,
    hy.map_eq]
  exact cy

end Dynamics.JointRotation.Join.Obstruction
