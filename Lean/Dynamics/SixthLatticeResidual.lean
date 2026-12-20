import Dynamics.SixthLatticeDistal

/-! # A marked residual preserving the nonzero single-layout signal

Normalize all sensors by one fixed nonzero scalar, allowing the code to
start at an arbitrary radius. Subtract the marked distal projection and
retain a bounded tensor with a nonzero integral. -/
open MeasureTheory Filter Topology Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Single.Failure
open Diagonal Saturation.Inverse.Relative Ordered
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 1024

variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}
    {moving : Set ι} (o : Failure μ U ρ moving)

theorem residual (hl : ∀ n, Law (ρ n)) (he : ∀ i, Ergodic (U i) μ)
    (hi : ∀ i, Measurable ⇑(U i)⁻¹) (co : ∀ i j, Commute (U i) (U j))
    (pure : Projected μ U ρ moving) :
    ∃ f : Slots ι → Model U o.R → ℂ, (∀ j, Measurable (f j)) ∧ (∀ j y, ‖f j y‖ ≤ 1) ∧
      (∫ y, ∏ j ∈ o.s, f j (y j) ∂o.ν) ≠ 0 ∧
      (μ.map (encode U o.hb))[f (.inl o.i)|centerField o] =ᵐ[μ.map (encode U o.hb)] 0 := by
  letI : CompactSpace (Metric.closedBall (0:ℂ) o.R) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  haveI := o.probability
  haveI : IsProbabilityMeasure (μ.map (encode U o.hb)) := isProbabilityMeasure_map o.hc.aemeasurable
  let k := (Sum.inl o.i : Slots ι)
  have hk : k ∈ o.s := o.active
  let t := o.s.erase k
  let p := fun y : Slots ι → Model U o.R => fun l : t => y l.val
  let q := fun y : Slots ι → Model U o.R => y k
  let C := max o.R 1
  have hC : 0 < C := zero_lt_one.trans_le (le_max_right _ _)
  let c := (C:ℂ)⁻¹
  have cn : c ≠ 0 := inv_ne_zero (by exact_mod_cast hC.ne')
  let z := fun (j : Slots ι) (y : Model U o.R) => c * sensor j y
  let u := fun y : t → Model U o.R => ∏ j, z j.val (y j)
  have hp : Measurable p := measurable_pi_lambda _ fun _ => measurable_pi_apply _
  have hq : MeasurePreserving q o.ν (μ.map (encode U o.hb)) :=
    ⟨measurable_pi_apply _,o.graph.marginal o.hc hl o.hu o.minimal.1 _⟩
  have mz j : Measurable (z j) := measurable_const.mul (sensor_cont j).measurable
  have bz (j : Slots ι) (y : Model U o.R) : ‖z j y‖ ≤ 1 := by
    unfold z c
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hC.le,inv_mul_le_one₀ hC]
    apply le_trans _ (le_max_left _ _)
    simpa only [sensor,dist_zero_right] using Metric.mem_closedBall.mp (y j 1).property
  have hu : Measurable u := univ.measurable_prod fun j _ =>
    (mz j.val).comp (measurable_pi_apply j)
  have bu (y) : ‖u y‖ ≤ 1 := by
    rw [show u y = ∏ j, z j.val (y j) from rfl,norm_prod]
    exact prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => bz _ _
  have ep (y) : u (p y) = ∏ j ∈ t, z j (y j) := by rw [← prod_coe_sort t]
  have zero : (∫ y, u (p y) ∂o.ν) = 0 := by
    simp_rw [ep,z,prod_mul_distrib]
    rw [integral_const_mul,o.graph.product o.hc o.minimal.1 (o.minimal.2.2.1 t (erase_ssubset hk))
      sensor sensor_cont]
    have cp : 0 < t.card := by
      rw [show t = o.s.erase k from rfl, card_erase_of_mem hk]
      have := o.minimal.2.1
      omega
    obtain ⟨j,hj⟩ := card_pos.mp cp
    exact mul_eq_zero_of_right _ (prod_eq_zero hj (o.centered j (mem_erase.mp hj).2))
  obtain ⟨b,mb,bb,cb,eb⟩ := subtract_marked hq hp
    (distalField_le (μ.map (encode U o.hb)) (modelTime U o.R o.i))
    (o.marked_product hl he hi co pure) (mz k) (bz k) hu bu zero
  let f := Function.update z k b
  have e : f k = b := Function.update_self _ _ _
  have rest (j) (hj : j ≠ k) : f j = z j := Function.update_of_ne hj _ _
  refine ⟨f,?_,?_,?_,?_⟩
  · intro j
    by_cases hj : j = k
    · rw [hj,e]; exact mb
    rw [rest j hj]; exact mz _
  · intro j
    by_cases hj : j = k
    · rw [hj,e]; exact bb
    rw [rest j hj]; exact bz _
  · have old (y) : (∏ j ∈ o.s, z j (y j)) = z k (q y) * u (p y) := by
      rw [ep]; exact (mul_prod_erase o.s (fun j => z j (y j)) hk).symm
    have new (y) : (∏ j ∈ o.s, f j (y j)) = b (q y) * u (p y) := by
      rw [← mul_prod_erase o.s _ hk,e,ep]
      exact congrArg (b (q y) * ·) (prod_congr rfl fun j hj => by rw [rest j (mem_erase.mp hj).1])
    have nz : (∫ y, ∏ j ∈ o.s, z j (y j) ∂o.ν) ≠ 0 := by
      simp_rw [z,prod_mul_distrib]
      rw [integral_const_mul,o.graph.tensors o.s sensor sensor_cont]
      exact mul_ne_zero (prod_ne_zero_iff.mpr fun _ _ => cn) o.signal
    simp_rw [old] at nz
    simp_rw [new]
    exact fun h => nz (eb.trans (by rw [h,mul_zero]))
  · change (μ.map (encode U o.hb))[f k | centerField o] =ᵐ[μ.map (encode U o.hb)] 0
    rw [e]
    exact cb

end Dynamics.JointRotation.Join.Single.Failure
