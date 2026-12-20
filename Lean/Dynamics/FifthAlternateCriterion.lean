import Dynamics.FifthAlternateProduct
import Dynamics.ThirdCriterion

/-! # A source-only spectral condition for the ordinary and weighted conclusions

No hypothesis about extensions, graph laws, or convergence of nontrivial
scalar powers is used. The extra condition is that one cut can separate
the two convolution spectra of each finite list of off-Kronecker tests.
-/
open MeasureTheory Filter Topology Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation.Join
open Diagonal Offset Convergence
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 1024
local instance msCriterion : MeasurableSpace Circle := borel Circle
local instance bsCriterion : BorelSpace Circle := ⟨rfl⟩
variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}

def ConvolutionSeparation (μ : Measure X) (U : ι → Equiv.Perm X) : Prop :=
  ∀ s : Finset (Slots ι), 3 ≤ s.card → ∀ v : Tests ι X,
    (∀ j, Measurable (v j)) → (∀ j x, ‖v j x‖ ≤ 1) →
    (∀ j ∈ s, ∀ i, OffKronecker μ (U i) (v j)) →
    ∃ i : ι, ∀ σ : Slots ι → Measure Circle,
      (∀ j, IsFiniteMeasure (σ j)) →
      (∀ j p, corr2 μ (U i) (U i) (v j) (v j) p = ∫ z, corrWave z p ∂σ j) →
      ∃ t b, t ⊂ s ∧ b ⊂ s ∧ Disjoint t b ∧ t ∪ b = s ∧
        (blockConvolution σ t 1) ⟂ₘ (blockConvolution σ b (-1))

theorem ConvolutionSeparation.ordinary (sep : ConvolutionSeparation μ U)
    (hl : ∀ n, Law (ρ n)) (he : ∀ i, Ergodic (U i) μ)
    (hi : ∀ i, Measurable ⇑(U i)⁻¹) (co : ∀ i j, Commute (U i) (U j))
    (pair : PairTests μ U ρ) (pure : PureTests μ U ρ) : Ordinary μ U ρ := by
  intro f mf bf
  have bm (i) : BM (f i) := ⟨mf i,1,zero_le_one,bf i⟩
  refine first_of_doubled hl he hi bm bf ?_
  by_contra bad
  have hu i := Pres.of_ergodic (he i) (hi i)
  obtain ⟨u,s,hs⟩ := minimal hl hu pair bm bad
  obtain ⟨v,hv,bv,off,nz⟩ := hs.off_witness hl he hi co pure
  obtain ⟨i,test⟩ := sep s hs.2.1 v hv bv off
  obtain ⟨σ,fin,rep,overlap⟩ := hs.convolution_obstruction hl hu co hv bv nz i
  obtain ⟨t,b,lt,lb,disj,union,sing⟩ := test σ fin rep
  exact overlap t b lt lb disj union sing

variable [TopologicalSpace.SeparableSpace (Lp ℂ 1 μ)]
  [TopologicalSpace.SeparableSpace (Lp ℂ 2 μ)]

theorem ConvolutionSeparation.of_cancel (sep : ConvolutionSeparation μ U)
    (hl : ∀ n, Law (ρ n)) (hc : Cancels ρ) (he : ∀ i, Ergodic (U i) μ)
    (hi : ∀ i, Measurable ⇑(U i)⁻¹) (co : ∀ i j, Commute (U i) (U j)) :
    Ordinary μ U ρ := by
  obtain ⟨ψ,hψ⟩ := system_tests he hi co
  obtain ⟨pair,pure⟩ := hψ ρ hl (countableAC_of_cancel hl hc) ((torusRotation ψ).flat hl hc)
  exact sep.ordinary hl he hi co pair pure

theorem ConvolutionSeparation.uniform (sep : ConvolutionSeparation μ U)
    (hl : ∀ n, Law (ρ n)) (ac : CountableAC ρ)
    (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (co : ∀ i j, Commute (U i) (U j)) : UniformReduction μ U ρ := by
  have hu j := Pres.of_ergodic (he j) (hi j)
  obtain ⟨ψ,hψ⟩ := system_tests he hi co
  refine Reduction.full ?_ hu
  intro g hg bg ε hε
  refine weighted_telescope hl hu hg (fun i => project_meas μ U _) bg
    (fun i => project_bound μ U _) ?_ ε hε
  intro v hv bv i eq δ hδ
  have ho : OffKronecker μ (U i) (v i) := by rw [eq]; exact residual i (hg i) (bg i)
  refine weighted_of_rotations (F := tensor U v) hl ac torusRotation ψ
    (tensor_measurable (fun j => (he j).toMeasurePreserving.measurable) hi hv)
    (tensor_bound bv) ?_ δ hδ
  intro r hr ar fr
  obtain ⟨pair,pure⟩ := hψ r hr ar fr
  have ord := sep.ordinary hr he hi co pair pure
  refine energy_limit hr hu (hu i) (co i) hv bv ?_ i
    (ho.spectrum (hu i) ⟨hv i,1,zero_le_one,bv i⟩).dispersed
  exact fun b => ord _ (fun j => (diff_bm (hu i) hv bv b j).1) (diff_bound _ bv b)

theorem ConvolutionSeparation.weighted (sep : ConvolutionSeparation μ U)
    (hl : ∀ n, Law (ρ n)) (ac : CountableAC ρ)
    (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (co : ∀ i j, Commute (U i) (U j)) (C : ℝ) (l : ℕ → Times ι → ℂ) (hc : 0 ≤ C)
    (hd : ∀ n m, ‖l n m‖ ≤ C * ρ n m) :
    (WeakTest μ U l ↔ StrongTest μ U l) ∧ (StrongTest μ U l ↔ FourierTest μ U l) :=
  tests_of_uniform (sep.uniform hl ac he hi co) (C := C) (fun n => ⟨hl n,hc,hd n⟩) he hi co

end Dynamics.JointRotation.Join
