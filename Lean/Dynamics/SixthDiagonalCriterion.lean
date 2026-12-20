import Dynamics.SixthDiagonalNorm

/-! # A and B in norm form, with all essentially bounded inputs -/
open Filter MeasureTheory Topology
noncomputable section
namespace Dynamics.JointRotation
open Offset Diagonal Convergence
variable {ι : Type} [Fintype ι] {ρ : ℕ → Times ι → ℝ}

theorem GlobalNorm.necessary (law : ∀ n, Law (ρ n)) (h : GlobalNorm ρ) : Cancels ρ :=
  necessity ((global_iff_norm law).mpr h)

theorem RetainedConstruction.norm_criterion (law : ∀ n, Law (ρ n))
    (construct : RetainedConstruction ι) : GlobalNorm ρ ↔ Cancels ρ :=
  (global_iff_norm law).symm.trans (construct.criterion law)

variable {X : Type} [MeasurableSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X}

def EssentialWeightedConclusion (μ : Measure X) (U : ι → Equiv.Perm X)
    (ρ : ℕ → Times ι → ℝ) : Prop :=
  EssentialReduction μ U ρ ∧ ∀ (C : ℝ) (l : ℕ → Times ι → ℂ), 0 ≤ C →
    (∀ n m, ‖l n m‖ ≤ C * ρ n m) →
      (EssentialWeakTest μ U l ↔ EssentialStrongTest μ U l) ∧
      (EssentialStrongTest μ U l ↔ FourierTest μ U l)

theorem UniformReduction.essential_weighted (red : UniformReduction μ U ρ)
    (law : ∀ n, Law (ρ n)) (he : ∀ i, Ergodic (U i) μ)
    (hi : ∀ i, Measurable ⇑(U i)⁻¹) (co : ∀ i j, Commute (U i) (U j)) :
    EssentialWeightedConclusion μ U ρ := by
  have hu i := Pres.of_ergodic (he i) (hi i)
  exact ⟨(uniform_iff_essential hu).mp red,
    fun C _ hc hd => essential_tests_of_uniform red (C := C)
      (fun n => ⟨law n,hc,hd n⟩) he hi co⟩

theorem RetainedConstruction.essential_weighted (ac : SubsequenceAC ρ)
    (law : ∀ n, Law (ρ n)) (construct : RetainedConstruction ι)
    (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (co : ∀ i j, Commute (U i) (U j)) : EssentialWeightedConclusion μ U ρ :=
  (construct.uniform law (countableAC_iff_subsequence.mpr ac) he hi co).essential_weighted
    law he hi co

end Dynamics.JointRotation
