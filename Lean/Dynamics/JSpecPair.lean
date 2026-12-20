import Dynamics.JSpecLimit
import Dynamics.JSpecCenter
import Dynamics.JSpecEmbed
import Dynamics.JSpecMean
import Dynamics.JSpecAtom
import Dynamics.JSpecPos
open Filter MeasureTheory Topology
open scoped BigOperators ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation
variable {ι X A : Type} [Fintype ι]

local instance measPairSpec : MeasurableSpace Circle := borel Circle
local instance borelPairSpec : BorelSpace Circle := ⟨rfl⟩

variable [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

/-- Spectral representation for centered correlations of commuting
transformations. The mean ergodic theorem removes the trivial frequency. -/
theorem auto_spectrum {U V : Equiv.Perm X} (he : Ergodic U μ) (hi : Measurable ⇑U⁻¹)
    (hv : Pres μ V) (co : Commute U V)
    (f : X → ℂ) (hf : BM f) (hz : (∫ x, f x ∂μ) = 0) :
    Represented (corr2 μ U V f f) := by
  have hu := Pres.of_ergodic he hi
  obtain ⟨ν,hfin,mom⟩ := two_dimensional_measure _
    (corr_pos μ hu hv co hf) (corr_symm μ hu hv co hf)
  have zero : ν {1} = 0 := by
    apply plane_no_atom
    simp only [mom, corr2, zpow_zero, Equiv.Perm.one_apply, zpow_natCast]
    exact ergodic_mean μ he hi hf hz
  have hp := Represented.basic ν zero
  simpa only [mom] using hp

theorem pair_spectra (U : ι → Equiv.Perm X) (he : ∀ i, Ergodic (U i) μ)
    (hi : ∀ i, Measurable ⇑(U i)⁻¹) (co : ∀ i j, Commute (U i) (U j)) :
    PairSpectra μ U := by
  have e (i : ι ⊕ ι) : Ergodic (useMap U i) μ := by cases i <;> exact he _
  have b (i : ι ⊕ ι) : Measurable ⇑(useMap U i)⁻¹ := by cases i <;> exact hi _
  have pr (i) := Pres.of_ergodic (e i) (b i)
  have c (i j : ι ⊕ ι) : Commute (useMap U i) (useMap U j) := by
    cases i <;> cases j <;> exact co _ _
  intro i j ne f g hf hg
  have h := corr_polarize μ (pr i) (pr j)
    (auto_spectrum μ (e i) (b i) (pr j) (c i j))
    (centerFn μ f) (fun x => conj (centerFn μ g x)) (center_bm μ hf) (centered_conj μ hg).1
    (center_vanish μ hf) (centered_conj μ hg).2
  simpa only [corr_centered μ (pr i) (pr j) hf hg,centeredPair] using represented_slots h i j ne

end Dynamics.JointRotation
