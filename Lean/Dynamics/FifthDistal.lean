import Dynamics.FifthDichotomy
import Dynamics.FifthMaximalJoin

/-! # The maximal compact tower is a relatively weakly mixing base -/
open MeasureTheory
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Relative
variable {Ω : Type} [m : MeasurableSpace Ω] [StandardBorelSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Equiv.Perm Ω}
theorem canonical_tower (ht : Pres μ T) : Tower μ (fun n => T^[n]) ⊥ (distalField μ T) := by
  haveI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  haveI : Fact ((1 : ENNReal) ≤ 2) := ⟨by norm_num⟩
  exact tower_distalField ht


theorem weak_distalField (ht : Pres μ T) :
    WeakOver μ (fun n => T^[n]) m (distalField μ T) :=
  weak_distalField_of_tower ht (canonical_tower ht)

theorem distal_structure (ht : Pres μ T) :
    InvariantTop T (distalField μ T) ∧
    Tower μ (fun n => T^[n]) ⊥ (distalField μ T) ∧
    WeakOver μ (fun n => T^[n]) m (distalField μ T) :=
  ⟨invariant_distalField μ T,canonical_tower ht,weak_distalField ht⟩

end Dynamics.JointRotation.Join.Saturation.Inverse.Relative
