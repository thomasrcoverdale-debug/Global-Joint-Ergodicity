import Dynamics.ThirdFocus
import Dynamics.ThirdFibre

/-! Actual retained layouts and equivariant extensions of the coded system.
The original lattice, exponents and one-layout laws are all fixed. -/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 850000

section Layouts
variable {ι X K Y : Type} [MeasurableSpace X] [MeasurableSpace K] [MeasurableSpace Y]
  {μ : Measure X} [IsProbabilityMeasure μ] {η : Measure Y}
  {U : ι → Equiv.Perm X} {V : ι → Equiv.Perm K} {W : ι → Equiv.Perm Y}
  {code : X → K} {x : Y → K}

def retainedMap (s : Finset (Slots ι)) (W : ι → Equiv.Perm Y)
    (a : PairTimes ι) (i : s) (y : Y) := graph W a y i.val

theorem retainedMap.preserving (s : Finset (Slots ι)) (hw : ∀ i, Pres η (W i))
    (a : PairTimes ι) (i : s) :
    MeasurePreserving (retainedMap s W a i) η η :=
  preserve hw i.val (slot a i.val)

theorem retainedMap.layout (s : Finset (Slots ι))
    {hu : ∀ i, Pres μ (U i)} {hc : Measurable code}
    (hv : ∀ i, Pres (μ.map code) (V i)) (hw : ∀ i, Pres η (W i))
    (hx : MeasurePreserving x η (μ.map code))
    (enc : ∀ i (n : ℤ) t, (V i ^ n) (code t) = code ((U i ^ n) t))
    (lift : ∀ i (n : ℤ), ∀ᵐ y ∂η, x ((W i ^ n) y) = (V i ^ n) (x y))
    (a : PairTimes ι) :
    MeasurePreserving (fun y i => x (retainedMap s W a i y)) η
      (keep s (pointLaw hu hc a)).toMeasure := by
  have hm : Measurable (fun z : K => fun i : s => retainedMap s V a i z) :=
    measurable_pi_lambda _ fun i => (preserving s hv a i).measurable
  have eq : (fun y i => x (retainedMap s W a i y)) =ᵐ[η]
      (fun z : K => fun i : s => retainedMap s V a i z) ∘ x := by
    refine (ae_all_iff.mpr (fun i : s => ?_)).mono fun _ h => funext h
    rcases i with ⟨j,hj⟩
    cases j <;> exact lift _ _
  refine ⟨measurable_pi_lambda _ fun i => hx.measurable.comp (preserving s hw a i).measurable,?_⟩
  rw [Measure.map_congr eq, ← Measure.map_map hm hx.measurable, hx.map_eq, Measure.map_map hm hc]
  change _ = Measure.map (fun y : Slots ι → K => fun i : s => y i.val)
    (μ.map (observed U code a))
  rw [Measure.map_map (measurable_pi_lambda _ fun _ => measurable_pi_apply _) (observed_meas hu hc a)]
  congr 1
  funext t i
  rcases i with ⟨j,hj⟩
  cases j <;> exact enc _ _ _

end Layouts

section Base
variable {I K : Type} [MeasurableSpace K]

theorem SlotEvents.trivial (γ : ProbabilityMeasure (I → K)) : SlotEvents γ id :=
  fun _ _ _ => EventuallyEq.rfl

end Base
end Dynamics.JointRotation.Join
