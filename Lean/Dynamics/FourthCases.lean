import Dynamics.FourthSignal
import Dynamics.FourthSpan

/-! Two concrete ways in which a reduced obstruction would have to
survive. Either the conditional joining retains a nonzero interaction
invisible to every exact product, or a single tuple of nonconstant
lines has a sampled return without the required score bound. -/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join
open Plane Offset
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1100000
variable {I K ι : Type} [Fintype I] [MeasurableSpace K]
  {m : Measure K} {k : ProbabilityMeasure (I → K)}
  {d : K → ℕ → Bool} {f : I → K → ℂ}
  {κ : Kernel (ℕ → Bool) K} {ξ : Kernel (I → ℕ → Bool) (I → K)}
  {χ : I → Option (I → ℕ) → K → ℂ}
  {ρ : ℕ → Times ι → ℝ} {u : Ultrafilter ℕ}
  {g : PairTimes ι → ProbabilityMeasure (I → K)}

def ResidualFibres (k : ProbabilityMeasure (I → K)) (d : K → ℕ → Bool)
    (f : I → K → ℂ) (κ : Kernel (ℕ → Bool) K) (ξ : Kernel (I → ℕ → Bool) (I → K)) : Prop :=
  ∃ᶠ q in ae (k.toMeasure.map (rotationTuple d)),
    (∫ y, ∏ i, f i (y i) ∂ξ q) ≠ 0 ∧
    (∀ a, ExactProduct (ξ q) a → ∀ i, ∃ c : ℂ, ∀ᵐ x ∂κ (q i), a i x = c) ∧
    ∀ i, ∃ v, slotActive (ξ q) (κ (q i)) i v = v ∧
      v ∉ lineSpan (slotExact (ξ q) (κ (q i)) i)

def UncoveredLine (ρ : ℕ → Times ι → ℝ) (g : PairTimes ι → ProbabilityMeasure (I → K))
    (k : ProbabilityMeasure (I → K)) (m : Measure K) (d : K → ℕ → Bool)
    (κ : Kernel (ℕ → Bool) K) (χ : I → Option (I → ℕ) → K → ℂ) : Prop :=
  ∃ (i : I) (n : I → ℕ) (A : Set (ℕ → Bool)), MeasurableSet A ∧
    (∀ j, ∃ᶠ t in ae (m.map d), ¬ ∃ c : ℂ, ∀ᵐ x ∂κ t, χ j (some n) x = c) ∧
    tensorValue (rotationCut d (fun j => χ j (some n)) i A) k ≠ 0 ∧
    let H := fun a => tensorValue (rotationCut d (fun j => χ j (some n)) i A) (g a)
    Joint.Strip.Positive (fun N => Joint.Strip.mean (twice (ρ N)) (fun a => ‖H a‖)) ∧
    ∃ ε > 0, ¬ ScoreCover H ε

theorem RotationData.alternative [Fintype ι] [IsMarkovKernel κ] [IsMarkovKernel ξ]
    [TopologicalSpace K] [TopologicalSpace.MetrizableSpace K] [BorelSpace K]
    [CompactSpace K] [SecondCountableTopology K] [IsProbabilityMeasure m]
    (R : RotationData k m d f κ ξ) (L : ExactList k m d κ ξ χ)
    (hf : ∀ i, BM (f i)) (hl : ∀ n, Law (ρ n)) (ac : CountableAC ρ)
    (hu : (u : Filter ℕ) ≤ atTop) (occ : Occurs (fun n => twice (ρ n)) u g k)
    (hs : Sides m k) (hg : ∀ a, Sides m (g a)) :
    ResidualFibres k d f κ ξ ∨ UncoveredLine ρ g k m d κ χ := by
  by_cases h : ∃ i, ∃ᶠ q in ae (k.toMeasure.map (rotationTuple d)),
      ∃ a, ExactProduct (ξ q) a ∧ ¬ ∃ c : ℂ, ∀ᵐ x ∂κ (q i), a i x = c
  · right
    obtain ⟨i,hi⟩ := h
    obtain ⟨n,A,hA,active,hk,pos⟩ := L.actual R i hi hl hu occ hs hg
    refine ⟨i,n,A,hA,active,hk,pos,?_⟩
    by_contra! covers
    exact excludes_transport_ac hl ac ((rotation_of_score_cover hl pos covers).toLocalWitness hl)
  · left
    have absent (i : I) : ∀ᵐ q ∂k.toMeasure.map (rotationTuple d),
        ¬ ∃ a, ExactProduct (ξ q) a ∧ ¬ ∃ c : ℂ, ∀ᵐ x ∂κ (q i), a i x = c :=
      not_frequently.mp (fun e => h ⟨i,e⟩)
    refine (R.signal.and_eventually (R.regular.and (ae_all_iff.mpr absent))).mono ?_
    rintro q ⟨nonzero,reg,none⟩
    refine ⟨nonzero,fun a ha i => Classical.byContradiction fun hc => none i ⟨a,ha,hc⟩,?_⟩
    intro i
    by_contra! span
    exact nonzero (tensor_zero_of_constant_products i hf (reg.2.1 i) (reg.2.2.1 i) span (none i))

end Dynamics.JointRotation.Join
