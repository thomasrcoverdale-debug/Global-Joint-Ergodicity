import Dynamics.ThirdRetained
import Dynamics.FifthGraphDistal
import Dynamics.FifthMaximalSubtract
import Dynamics.FifthKernelDistal
import Dynamics.FifthPureSelect
import Dynamics.FifthSaturationEnd

/-! # A marked test with the required centering and a surviving signal -/
noncomputable section
open MeasureTheory Filter Finset Topology ProbabilityTheory
open scoped Classical
namespace Dynamics.JointRotation.Join
open Diagonal Saturation.Inverse.Relative Ordered
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1024

theorem kept_integral {I K : Type} [MeasurableSpace K] (s : Finset I)
    (ν : ProbabilityMeasure (I → K)) (f : I → K → ℂ) (hf : ∀ i, Measurable (f i)) :
    tensorValue (fun j : s => f j.val) (keep s ν) =
      ∫ y, ∏ i ∈ s, f i (y i) ∂ν.toMeasure := by
  have mp : Measurable (fun y : I → K => fun j : s => y j.val) :=
    measurable_pi_lambda _ fun _ => measurable_pi_apply _
  have hm : Measurable (fun y : s → K => ∏ j : s, f j.val (y j)) :=
    univ.measurable_prod fun j _ => (hf _).comp (measurable_pi_apply _)
  rw [tensorValue,keep,ProbabilityMeasure.toMeasure_map,
    integral_map mp.aemeasurable hm.aestronglyMeasurable]
  simp only [← prod_coe_sort s]

namespace Obstruction
variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}
  {o : Obstruction μ U ρ}

theorem model_pres (o : Obstruction μ U ρ) (i : ι) :
    Pres (μ.map (encode U o.hb)) (modelTime U o.R i) := by
  intro z
  have ms := (modelTime_cont U o.R i z).measurable
  have eq : ⇑(modelTime U o.R i ^ z) ∘ encode U o.hb =
      encode U o.hb ∘ ⇑(U i ^ z) := funext fun x => (modelTime_eq o.hb U i z x).symm
  refine ⟨ms,?_⟩
  rw [Measure.map_map ms o.hc,eq,← Measure.map_map o.hc (o.hu i z).measurable,
    (o.hu i z).map_eq]

structure Marked (o : Obstruction μ U ρ) (i : ι)
    (f : Slots ι → Model U o.R → ℂ) : Prop where
  measurable : ∀ j, Measurable (f j)
  bounded : ∀ j y, ‖f j y‖ ≤ 1
  unchanged : ∀ j, j ≠ o.i → f j = sensor j
  centered : (μ.map (encode U o.hb))[f o.i |
    distalField (μ.map (encode U o.hb)) (modelTime U o.R i)] =ᵐ[μ.map (encode U o.hb)] 0
  signal : (∫ y, o.test y ∂o.ν) = 2 * ∫ y, ∏ j ∈ o.s, f j (y j) ∂o.ν

theorem Reduced.marked (h : o.Reduced)
    (hl : ∀ n, Law (ρ n)) (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (co : ∀ i j, Commute (U i) (U j)) (pure : PureTests μ U ρ) (i : ι) :
    ∃ f, o.Marked i f := by
  letI : CompactSpace (Metric.closedBall (0:ℂ) o.R) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  haveI := o.probability
  haveI : IsProbabilityMeasure (μ.map (encode U o.hb)) := isProbabilityMeasure_map o.hc.aemeasurable
  let t := o.s.erase o.i
  let p := fun y : Slots ι → Model U o.R => fun l : t => y l.val
  let q := fun y : Slots ι → Model U o.R => y o.i
  let u := fun y : t → Model U o.R => ∏ j, sensor j.val (y j)
  have hp : Measurable p := measurable_pi_lambda _ fun _ => measurable_pi_apply _
  have hq : MeasurePreserving q o.ν (μ.map (encode U o.hb)) :=
    ⟨measurable_pi_apply _,o.graph.marginal o.hc hl o.hu o.minimal.1 _⟩
  have bs (j : Slots ι) (y : Model U o.R) : ‖sensor j y‖ ≤ 1 := by
    apply le_trans _ h.unit.le
    simpa only [sensor,dist_zero_right] using Metric.mem_closedBall.mp (y j 1).property
  have hu : Measurable u := univ.measurable_prod fun j _ =>
    (sensor_cont j.val).measurable.comp (measurable_pi_apply j)
  have bu (y) : ‖u y‖ ≤ 1 := by
    rw [show u y = ∏ j, sensor j.val (y j) from rfl,norm_prod]
    exact prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => bs _ _
  have ep (y) : u (p y) = ∏ j ∈ t, sensor j (y j) := by rw [← prod_coe_sort t]
  have hz : (∫ y, u (p y) ∂o.ν) = 0 := by
    simp_rw [ep]
    rw [o.graph.product o.hc o.minimal.1 (o.minimal.2.2.1 t (erase_ssubset o.active))
      sensor sensor_cont]
    have cp : 0 < t.card := by
      rw [show t = o.s.erase o.i from rfl, card_erase_of_mem o.active]
      have := o.minimal.2.1
      omega
    obtain ⟨j,hj⟩ := card_pos.mp cp
    exact prod_eq_zero hj (o.centered j (mem_erase.mp hj).2)
  obtain ⟨b,mb,bb,cb,eb⟩ := subtract_marked hq hp
    (distalField_le (μ.map (encode U o.hb)) (modelTime U o.R i))
    (o.marked_product hl he hi co pure i) (sensor_cont o.i).measurable (bs o.i) hu bu hz
  let f := Function.update (sensor (U := U) (R := o.R)) o.i b
  have e : f o.i = b := Function.update_self _ _ _
  have rest (j) (hj : j ≠ o.i) : f j = sensor j := Function.update_of_ne hj _ _
  refine ⟨f,?_,?_,rest,by rw [e]; exact cb,?_⟩
  · intro j
    by_cases hj : j = o.i
    · rw [hj,e]; exact mb
    rw [rest j hj]; exact (sensor_cont _).measurable
  · intro j
    by_cases hj : j = o.i
    · rw [hj,e]; exact bb
    rw [rest j hj]; exact bs _
  · have old (y) : o.test y = sensor o.i (q y) * u (p y) := by
      rw [ep]; exact (mul_prod_erase o.s (fun j => sensor j (y j)) o.active).symm
    have new (y) : (∏ j ∈ o.s, f j (y j)) = b (q y) * u (p y) := by
      rw [← mul_prod_erase o.s _ o.active,e,ep]
      exact congrArg (b (q y) * ·) (prod_congr rfl fun j hj => by rw [rest j (mem_erase.mp hj).1])
    simp_rw [old,new]
    exact eb

variable {i : ι} {f : Slots ι → Model U o.R → ℂ}

theorem Marked.support (h : o.Marked i f) :
    ∃ θ : ProbabilityMeasure (Slots ι → Model U o.R),
      Occurs (fun n => twice (ρ n)) o.u o.graphs θ ∧
      tensorValue (fun j : o.s => f j.val) (keep o.s θ) ≠ 0 := by
  have pos : (∫ y, ∏ j ∈ o.s, f j (y j) ∂o.ν) ≠ 0 := fun z =>
    o.test_nonzero (h.signal.trans (by rw [z,mul_zero]))
  have bm : BM (fun y : Slots ι → Model U o.R => ∏ j ∈ o.s, f j (y j)) := by
    refine ⟨o.s.measurable_prod (fun j _ => (h.measurable j).comp (measurable_pi_apply j)),
      1,zero_le_one,fun y => ?_⟩
    rw [norm_prod]
    exact prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => h.bounded _ _
  letI : CompactSpace (Metric.closedBall (0:ℂ) o.R) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  obtain ⟨θ,occ,nz⟩ := o.nested.select_measurable bm pos
  exact ⟨θ,occ,by rw [kept_integral o.s θ f h.measurable]; exact nz⟩

theorem Marked.decay (h : o.Marked i f) :
    letI : CompactSpace (Metric.closedBall (0:ℂ) o.R) :=
      isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    letI : IsProbabilityMeasure (μ.map (encode U o.hb)) := isProbabilityMeasure_map o.hc.aemeasurable
    ∀ᵐ x ∂μ.map (encode U o.hb), ∀ a : Model U o.R → ℂ, Measurable a →
      (∀ y, ‖a y‖ ≤ 1) → Tendsto (Dynamics.Joint.Strip.Cesaro (fun n =>
        ‖∫ y, f o.i ((modelTime U o.R i)^[n] y) * a y
          ∂condExpKernel (μ.map (encode U o.hb))
            (distalField (μ.map (encode U o.hb)) (modelTime U o.R i)) x‖)) atTop (𝓝 0) := by
  letI : CompactSpace (Metric.closedBall (0:ℂ) o.R) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  haveI : IsProbabilityMeasure (μ.map (encode U o.hb)) := isProbabilityMeasure_map o.hc.aemeasurable
  exact distal_coefficients (o.model_pres i)
    ⟨h.measurable _,1,zero_le_one,h.bounded _⟩ h.centered

end Obstruction
end Dynamics.JointRotation.Join

