import Dynamics.JAUniform
import Dynamics.JAffineCoeff
open Filter MeasureTheory Topology
open scoped BigOperators ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation
variable {ι X A : Type} [Fintype ι]

variable {K G M : Type} [AddCommGroup K] [MeasurableSpace K] [MeasurableAdd K]
    [CommGroup G] [AddCommGroup M] [DistribMulAction G M] [FaithfulSMul G M]
    {ρ : ℕ → Times ι → ℝ}

/-- Uniform scalar-weight estimate for affine character tensors having at least
one infinite frequency orbit. Only the one-step action on characters is required. -/
theorem weighted_affine (h : ∀ n, Law (ρ n)) (hc : Cancels ρ)
    (μ : Measure K) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    {χ : M → K → Circle}
    (value : ∀ m x y, χ m (x+y) = χ m x * χ m y)
    (label : ∀ m n x, χ (m+n) x = χ m x * χ n x)
    (sep : ∀ m, m ≠ 0 → ∃ x, χ m x ≠ 1)
    {U : ι → Equiv.Perm K} {L : ι → K ≃+ K} {b : ι → K} {a : ι → G}
    (aff : ∀ i x, U i x = b i + L i x)
    (dual : ∀ i v y, χ v (L i y) = χ ((a i) • v) y)
    (hu : ∀ i, Measurable ⇑(U i)) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (hf : ∀ v, Measurable (fun x => (χ v x : ℂ)))
    (u : ι → M) (i : ι) (inf : (Set.range fun n : ℤ => (a i ^ n) • u i).Infinite)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ w : Times ι → ℂ, (∀ m, ‖w m‖ ≤ 1) →
      wError μ (ρ n) (tensor U (fun j x => (χ (u j) x : ℂ))) w < ε :=
  weighted_of_labels h hc (tensor_measurable hu hi (fun j => hf (u j)))
    (tensor_bound (fun j x => (Circle.norm_coe (χ (u j) x)).le)) a u i inf
    (covariance_of_affine μ value label sep aff dual u) ε hε

end Dynamics.JointRotation
