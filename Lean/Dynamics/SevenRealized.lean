import Dynamics.SevenCoupledAction
import Dynamics.SevenOrbitSelector

/-! # Data from the counted edge argument on the original law -/
open MeasureTheory ProbabilityTheory Filter
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Profiles
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 2200

variable {U Q Y I N Γ : Type} [MeasurableSpace U] [MeasurableSpace Q] [MeasurableSpace Y]
    [Fintype I] [AddCommGroup Γ]

inductive Realized (ν : Measure U) (ρ : Measure Q) (κ : Kernel U Y)
    (ξ : Kernel Q (I → Y)) (e : I → Q → U) (π : Kernel Q Q) (L : N → Y → ℂ)
    (D : N → Set U) (E : N → I → U → Set Q) (A : Set Q)
    (P : Γ → U → U) (T : Γ → Y ≃ᵐ Y) : Prop where
  | mk {H Z : Type} [MetricSpace H] [Nonempty H] [MeasurableSpace H] [BorelSpace H]
      [SecondCountableTopology H] [AddCommGroup Z] [AddAction Z H] [IsIsometricVAdd Z H]
      (name : U → Option N → H) (hm : ∀ n, Measurable (fun t => name t n))
      (shift : Γ →+ Z)
      (act : ∀ᵐ u ∂ν, ∀ n, eligible ρ D E A u n → ∀ g,
        Function.uncurry name (timeLabel ρ κ L D E A (P g) (T g) (u,n)) = shift g +ᵥ name u n)
      (coord : ∃ f : H → ℝ, Continuous f ∧ ∀ᵐ u ∂ν,
        (∀ l : Fibre ρ D E A u, 0 < f (name u l.val)) ∧
          Summable (fun l : Fibre ρ D E A u => (f (name u l.val)) ^ 2))
      (r s : I) (ne : r ≠ s) (p : Q → Z)
      (mp : ∀ (c : H) (k : Z), Measurable (fun q => dist (p q +ᵥ c) (k +ᵥ c)))
      (hits : ∀ᵐ z ∂ρ ⊗ₘ π, z.1 ∈ A → ∀ n, eligible ρ D E A (e r z.2) n →
        Function.uncurry name (target ρ ξ e L D E A r s (z.2,n)) = p z.1 +ᵥ name (e r z.2) n)

end Dynamics.JointRotation.Join.Profiles
