import Mathlib.Probability.Kernel.Condexp
import Mathlib.Probability.ConditionalProbability

/-! # Conditional probabilities on a finite partition

Kernel evaluations are measurable in the label and hence constant throughout
each cell. Integrating there gives the normalized restriction at every
point of a positive cell. -/
open MeasureTheory MeasurableSpace ProbabilityTheory
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Cells
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 1600

variable {X : Type} [m₀ : MeasurableSpace X] [StandardBorelSpace X]
  {ν : Measure X} [IsProbabilityMeasure ν] {k : ℕ} {c : X → Fin k}

theorem cell_kernel_at (hc : Measurable c) (x : X) (hp : 0 < ν (c ⁻¹' {c x})) :
    condExpKernel ν (MeasurableSpace.comap c ⊤) x = ProbabilityTheory.cond ν (c ⁻¹' {c x}) := by
  let m := MeasurableSpace.comap c ⊤
  letI : MeasurableSpace X := m₀
  have hm : m ≤ m₀ := hc.comap_le
  let s := c ⁻¹' {c x}
  have hs : MeasurableSet[m] s := ⟨{c x}, trivial, rfl⟩
  let κ := condExpKernel ν m
  ext t ht
  have cm : Measurable[m] fun y => κ y t := measurable_condExpKernel ht
  have same (y : X) (hy : y ∈ s) : κ y t = κ x t := by
    obtain ⟨d,_,hd⟩ := cm (measurableSet_singleton (κ x t))
    change c ⁻¹' d = (fun z => κ z t) ⁻¹' {κ x t} at hd
    have hx : x ∈ c ⁻¹' d := by rw [hd]; exact Set.mem_singleton _
    have hy' : y ∈ c ⁻¹' d := by
      change c y ∈ d
      rw [show c y = c x from hy]
      exact hx
    rw [hd] at hy'
    exact hy'
  have idm : Measurable[m₀,m.prod m₀] (fun y => (id y,id y)) :=
    (measurable_id'' hm).prodMk measurable_id
  have sub : (κ x t) * ν s = ν (s ∩ t) := by
    have eq := congrArg (fun u : @Measure (X × X) (m.prod m₀) => u (s ×ˢ t))
      (compProd_trim_condExpKernel (μ := ν) hm)
    dsimp only at eq
    rw [Measure.compProd_apply_prod hs ht, Measure.map_apply idm (hs.prod ht)] at eq
    have e : (∫⁻ y in s, κ y t ∂ν.trim hm) = κ x t * ν s := by
      rw [setLIntegral_congr_fun (g := fun _ => κ x t) hs (ae_of_all _ same),
        setLIntegral_const,trim_measurableSet_eq hm hs]
    exact e.symm.trans eq
  rw [ProbabilityTheory.cond_apply' ht]
  change κ x t = (ν s)⁻¹ * ν (s ∩ t)
  rw [← sub,mul_left_comm,ENNReal.inv_mul_cancel hp.ne' (measure_ne_top _ _),mul_one]

theorem cell_kernel (hc : Measurable c) (hp : ∀ i, 0 < ν (c ⁻¹' {i})) :
    ∀ᵐ x ∂ν, condExpKernel ν (MeasurableSpace.comap c ⊤) x =
      ProbabilityTheory.cond ν (c ⁻¹' {c x}) :=
  ae_of_all _ fun x => cell_kernel_at hc x (hp _)

end Dynamics.JointRotation.Cells
