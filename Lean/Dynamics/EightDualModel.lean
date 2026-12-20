import Dynamics.EightDual
import Dynamics.EightWeakMixing

/-! # Input supplied by the compact dual for the three-dot example -/
open MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace Dynamics.ThreeDot
variable {X : Type} [MeasurableSpace X]

structure Example (μ : Measure X) (U V : Equiv.Perm X) (h : X → ℂ) : Prop where
  commute : Commute U V
  presU : MeasurePreserving U μ μ
  presV : MeasurePreserving V μ μ
  invU : Measurable ⇑U⁻¹
  invV : Measurable ⇑V⁻¹
  mixU : Mixing μ U
  mixV : Mixing μ V
  mixD : Mixing μ (U * V⁻¹)
  mixD' : Mixing μ (V * U⁻¹)
  mixProd : Mixing (μ.prod μ) (U.prodCongr V)
  meas : Measurable h
  unit : ∀ x, ‖h x‖ = 1
  real : ∀ x, star (h x) = h x
  mean : (∫ x, h x ∂μ) = 0
  triple : ∀ k : ℕ, (∫ x, h x * h ((U ^ k) x) * h ((V ^ k) x) ∂μ) =
    if ∃ j : ℕ, k = 2^j then 1 else 0

end Dynamics.ThreeDot
