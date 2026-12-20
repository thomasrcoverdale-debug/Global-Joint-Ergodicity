import Dynamics.SevenSyncWitness
import Dynamics.SevenPartners

/-! # The two product laws for the representative comparison

Use the unconditional pair of slots and the common global draw. There
is no claim that the slot pair stays independent on a profile event. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Profiles.FixedBase
open Plane.Shared
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 1800

variable {U Q Y I N : Type} [MeasurableSpace U] [MeasurableSpace Q]
  [MeasurableSpace Y] [Fintype I] {ν : Measure U} {ρ : Measure Q} {κ : Kernel U Y}
  {ξ : Kernel Q (I → Y)} {e : I → Q → U} {K : I → Kernel U Q}
  {π : Kernel Q Q} {L : N → Y → ℂ} {D : N → Set U}
  {W : I → N → Set Q} {E : N → I → U → Set Q}
  (h : FixedBase ν ρ κ ξ e K π L D W E)
  [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
include h

omit [IsProbabilityMeasure ρ] in
theorem distinct_product (i j : I) (ne : i ≠ j) :
    ρ.map (fun q => (e i q,e j q)) = ν.prod ν := by
  ext s hs
  have mm := (h.meas i).prodMk (h.meas j)
  rw [Measure.map_apply mm hs,h.mix i,Measure.bind_apply (mm hs) (K i).aemeasurable,
    Measure.prod_apply hs]
  apply lintegral_congr_ae
  filter_upwards [h.point i,h.pair i j ne] with t hp hq
  have mp : MeasurePreserving (e j) (K i t) ν := ⟨h.meas j,hq⟩
  refine Eq.trans ?_ (mp.measure_preimage (measurable_prodMk_left hs).nullMeasurableSet)
  apply measure_congr
  refine eventuallyEq_set.mpr ?_
  filter_upwards [hp] with q he
  simp only [mem_preimage,he]

variable [IsMarkovKernel π]
theorem coupling (i j : I) (ne : i ≠ j) :
    (ρ ⊗ₘ π).map (fun z => (e j z.2,e i z.2)) = ν.prod ν ∧
    (ρ ⊗ₘ π).map (fun z => (e i z.2,z.1)) = ν.prod ρ := by
  refine ⟨?_, h.local_global_law i⟩
  have snd : (ρ ⊗ₘ π).map Prod.snd = ρ := (Measure.snd_compProd ρ π).trans h.glob.symm
  exact (Measure.map_map ((h.meas j).prodMk (h.meas i)) measurable_snd).symm.trans
    (by rw [snd,h.distinct_product j i ne.symm])

end Dynamics.JointRotation.Join.Profiles.FixedBase
