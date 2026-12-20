import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.MeasurableSpace.Invariants

open MeasureTheory MeasurableSpace Filter Topology Finset
open scoped Classical
noncomputable section
namespace Mixed
variable {X : Type} [MeasurableSpace X]
def bit (b : Bool) : ℝ := if b then 1 else 0
def mass {m : ℕ} (μ : Measure X) (w : X → Fin m → Bool) (b : Fin m → Bool) : ℝ :=
  μ.real {x | w x = b}
def entropy {m : ℕ} (μ : Measure X) (w : X → Fin m → Bool) : ℝ :=
  ∑ b, -(mass μ w b) * Real.log (mass μ w b)
def word (T : X → X) (A : Set X) (m : ℕ) (x : X) (j : Fin m) : Bool :=
  decide (T^[j.val] x ∈ A)
def ZeroEntropy (μ : Measure X) (T : X → X) : Prop :=
  ∀ A : Set X, MeasurableSet A →
    Tendsto (fun m => entropy μ (word T A m) / (m:ℝ)) atTop (𝓝 0)
def IndLimit (μ : Measure X) (T S : X → X) (d : ℕ → ℕ) : Prop :=
  ∀ A : Set X, MeasurableSet A → ∀ g : X → ℝ, Measurable g → (∃ C : ℝ, ∀ x, |g x| ≤ C) →
    Tendsto (fun N : ℕ => ∫ x, |(∑ n ∈ range N,
      A.indicator (fun _ => (1:ℝ)) (T^[n+1] x) * g (S^[d (n+1)] x)) / (N:ℝ) -
      μ[A.indicator (fun _ => (1:ℝ))|invariants T] x * μ[g|invariants S] x| ∂μ)
      atTop (𝓝 0)
end Mixed
