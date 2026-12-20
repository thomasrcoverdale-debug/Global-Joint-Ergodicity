import Dynamics.EightPhases
import Dynamics.EightSeqClasses

/-! # The global problems in real exponential-sum form
The tuple has any finite index type. Using Fin ℓ gives exactly ℓ sequences.
The hypotheses include the rational points of the torus. No sublinear
growth, injectivity, transversality, or distinctness assumptions occur. -/
open Filter MeasureTheory Topology Finset
open scoped Classical ENNReal
noncomputable section
namespace Dynamics.JointRotation.Sequences
variable {ι : Type} [Fintype ι] (a : ι → ℕ → ℤ)

/-- Kuca Problem 1, with equidistribution written as in Lemma 2.4(i). -/
theorem kuca_problem_1_phases : ClassCommuting a ↔ AllPhases a :=
  (kuca_classes a).trans (allPhases_iff a).symm

/-- Frantzikinakis Problem 1, equation (5) implies joint ergodicity.
This direction works on arbitrary probability spaces. -/
theorem frantzikinakis_problem_1 (h : AllPhases a)
    {Y : Type} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    (V : Equiv.Perm Y) (he : Ergodic V ν) (hi : Measurable ⇑V⁻¹)
    (F : ι → Lp ℂ ∞ ν) :
    Tendsto (fun N : ℕ => (N : ℂ)⁻¹ • ∑ n ∈ range N,
      rowClass a (U := fun _ => V) (fun _ => Pres.of_ergodic he hi) F n)
      atTop (𝓝 (ConstantMean F)) :=
  frantzikinakis_classes a ((allPhases_iff a).mp h) ν V he hi F

/-- The universal single-map property is also necessary and sufficient. -/
theorem single_problem_1_iff : ClassSingleMap a ↔ AllPhases a :=
  (single_classes a).trans (allPhases_iff a).symm

end Dynamics.JointRotation.Sequences
