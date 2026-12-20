import Dynamics.EightSeqLp

/-! # The sequence problems in the L∞ to L² formulation -/
open Filter MeasureTheory Topology Finset
open scoped Classical ENNReal
noncomputable section
namespace Dynamics.JointRotation.Sequences
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 1800
variable {ι : Type} [Fintype ι] (a : ι → ℕ → ℤ)

def ClassCommuting : Prop :=
  ∀ {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    (V : ι → Equiv.Perm Y) (he : ∀ i, Ergodic (V i) ν) (hi : ∀ i, Measurable ⇑(V i)⁻¹),
    (∀ i j, Commute (V i) (V j)) → ∀ F : ι → Lp ℂ ∞ ν,
      ClassLimit a (U := V) (fun i => Pres.of_ergodic (he i) (hi i)) F

def ClassSingleMap : Prop :=
  ∀ {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    (V : Equiv.Perm Y) (he : Ergodic V ν) (hi : Measurable ⇑V⁻¹),
    ∀ F : ι → Lp ℂ ∞ ν, ClassLimit a (U := fun _ => V) (fun _ => Pres.of_ergodic he hi) F

theorem kuca_classes : ClassCommuting a ↔ Fourier a := by
  refine Iff.trans ?_ (kuca_standard a)
  constructor
  · intro h Y _ _ ν _ V he hi co
    exact (all_classes a (U := V) (fun i => Pres.of_ergodic (he i) (hi i))).mp (h ν V he hi co)
  · intro h Y _ _ ν _ V he hi co
    exact (all_classes a (U := V) (fun i => Pres.of_ergodic (he i) (hi i))).mpr (h ν V he hi co)

theorem single_classes : ClassSingleMap a ↔ Fourier a := by
  refine Iff.trans ?_ (single_standard a)
  constructor
  · intro h Y _ _ ν _ V he hi
    exact (all_classes a (U := fun _ => V) (fun _ => Pres.of_ergodic he hi)).mp (h ν V he hi)
  · intro h Y _ _ ν _ V he hi
    exact (all_classes a (U := fun _ => V) (fun _ => Pres.of_ergodic he hi)).mpr (h ν V he hi)

theorem frantzikinakis_classes (h : Fourier a)
    {Y : Type} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    (V : Equiv.Perm Y) (he : Ergodic V ν) (hi : Measurable ⇑V⁻¹)
    (F : ι → Lp ℂ ∞ ν) :
    Tendsto (fun N : ℕ => (N : ℂ)⁻¹ • ∑ n ∈ range N,
      rowClass a (U := fun _ => V) (fun _ => Pres.of_ergodic he hi) F n)
      atTop (𝓝 (ConstantMean F)) :=
  (all_classes a (U := fun _ => V) (fun _ => Pres.of_ergodic he hi)).mpr
    (frantzikinakis_problem_one a h ν V he hi) F

end Dynamics.JointRotation.Sequences
