import Dynamics.NextEquivalence
import Dynamics.NextFiltration

/-! Consequences of the single-direction difference condition.
For the unweighted result only cancellation on the actual product
spectrum of this system is needed. -/
open MeasureTheory Filter Topology Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Diagonal.DifferenceFamily
open Offset Convergence
variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ} {f : ι → X → ℂ}
  {k : ι} {G : ℕ → ι → (X → ℂ) → Prop}

theorem unweighted (h : DifferenceFamily μ U k G)
    (mono : ∀ r s, r ≤ s → ∀ i g, G r i g → G s i g) (dense : DenseLevels μ G)
    (hl : ∀ n, Law (ρ n)) (hc : CancelsOn (eigenProduct μ U) ρ)
    (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (co : ∀ i j, Commute (U i) (U j)) (hf : ∀ i, BM (f i)) :
    Tendsto (fun n => ∫ x, ‖average (ρ n) U f x - ∏ i, ∫ y, f i y ∂μ‖ ^ 2 ∂μ)
      atTop (𝓝 0) :=
  (h.all_good hl he hi co (pure_of_control hl hc he hi) mono dense hf).sq hl
    (fun i => Pres.of_ergodic (he i) (hi i)) hf

theorem uniform (h : DifferenceFamily μ U k G)
    (mono : ∀ r s, r ≤ s → ∀ i g, G r i g → G s i g) (dense : DenseLevels μ G)
    (hl : ∀ n, Law (ρ n)) (ac : CountableAC ρ)
    (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (co : ∀ i j, Commute (U i) (U j)) (ct : (eigenProduct μ U).Countable) :
    UniformReduction μ U ρ := by
  obtain ⟨ψ,hψ⟩ := countable_flat (eigenProduct μ U) ct
  refine uniform_of_flat hl ac ψ (fun i => Pres.of_ergodic (he i) (hi i)) co ?_
  intro r hr _ flat v hv bv
  exact h.all_good hr he hi co (pure_of_control hr (hψ r hr flat) he hi) mono dense
    (fun j => ⟨hv j,1,zero_le_one,bv j⟩)

theorem theorem_B [TopologicalSpace.SeparableSpace (Lp ℂ 2 μ)]
    (h : DifferenceFamily μ U k G)
    (mono : ∀ r s, r ≤ s → ∀ i g, G r i g → G s i g) (dense : DenseLevels μ G)
    (hl : ∀ n, Law (ρ n)) (ac : CountableAC ρ)
    (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (co : ∀ i j, Commute (U i) (U j)) :
    UniformReduction μ U ρ ∧ ∀ (C : ℝ) (l : ℕ → Times ι → ℂ), 0 ≤ C →
      (∀ n m, ‖l n m‖ ≤ C * ρ n m) →
      (WeakTest μ U l ↔ StrongTest μ U l) ∧ (StrongTest μ U l ↔ FourierTest μ U l) := by
  have red := h.uniform mono dense hl ac he hi co
    (eigenProduct_countable (fun i => Pres.of_ergodic (he i) (hi i)))
  exact ⟨red,fun C _ hc hd => tests_of_uniform red (C := C) (fun n => ⟨hl n,hc,hd n⟩) he hi co⟩

end Dynamics.JointRotation.Diagonal.DifferenceFamily
