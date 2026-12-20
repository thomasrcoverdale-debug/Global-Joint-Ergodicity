import Dynamics.SevenOrbitAction
import Dynamics.SevenCommonTransport

/-! # Time on the retained slots and the corresponding shifts

The homomorphisms are the integer powers of the actual generators.
The permutations on parameters are their images in the coded action. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join
open Saturation.Inverse.Ordered
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 1800
namespace Orbit
variable {ι X J : Type} {U : ι → Equiv.Perm X}
  (P : group U →* Equiv.Perm (ℕ → Bool))

def powers (input : J → ι) (j : J) : ℤ →+ Additive (group U) where
  toFun n := Additive.ofMul (generator U (input j) ^ n)
  map_zero' := by rw [zpow_zero]; rfl
  map_add' m n := by rw [zpow_add]; rfl

def retained (input : J → ι) (j : J) : Equiv.Perm (ℕ → Bool) :=
  P (generator U (input j))

theorem retained_laws (co : ∀ i j, Commute (U i) (U j))
    {ν : Measure (ℕ → Bool)} (pres : ∀ g, MeasurePreserving ⇑(P g) ν ν) (input : J → ι) :
    (∀ j, JointRotation.Pres ν (retained P input j)) ∧
    (∀ (j : J) (n : ℤ), atTime P input j n = ⇑((retained P input j)^n)) ∧
    (∀ j k, Commute (retained P input j) (retained P input k)) := by
  refine ⟨fun j n => ?_,fun j n => ?_,fun j k => ?_⟩
  · unfold retained
    rw [← map_zpow]
    exact pres _
  · unfold retained atTime
    rw [map_zpow]
  · let g := generator U (input j)
    let h := generator U (input k)
    change P g * P h = P h * P g
    rw [← map_mul,← map_mul,show g*h = h*g from Subtype.ext (group_comm co g h)]

end Orbit
namespace Profiles.GroupField
open Dynamics.Joint.Strip.Labels

variable {U Q Y I N : Type} [MeasurableSpace U] [MeasurableSpace Q] [MeasurableSpace Y]
    [Fintype I] {ν : Measure U} {ρ : Measure Q} {κ : Kernel U Y} [IsMarkovKernel κ]
    {L : N → Y → ℂ} {D : N → Set U} {E : N → I → U → Set Q}
    {A : Set Q} {pos : 0 < ρ A} (b : GroupField ν ρ κ L D E A pos)
    {J H Z : Type} [AddCommGroup Z] [AddAction Z H]

theorem carries_travel [Countable J] {T : J → ℤ → U → U}
    {shift : J → ℤ →+ Z} {R : J → ℤ → Y ≃ᵐ Y} {name : U → Option N → H}
    (pres : ∀ j n, MeasurePreserving (T j n) ν ν)
    (travel : ∀ᵐ t ∂ν, ∀ j n, Travel ρ κ L D E A pos name t (T j n t) (R j n) (shift j n)) :
    ∀ᵐ t ∂ν, ∀ j n, Carries (b.names name t) (b.names name (T j n t)) (shift j n) := by
  have full : ∀ᵐ t ∂ν, ∀ j n, T j n t ∈ b.core := ae_all_iff.mpr fun j =>
    ae_all_iff.mpr fun n => (pres j n).quasiMeasurePreserving.ae b.full
  filter_upwards [b.full,full,travel] with t ht hs he j n
  obtain ⟨_,e,eq⟩ := b.move ht (hs j n) (he j n)
  exact ⟨e,fun l => (eq l).1⟩

end Profiles.GroupField
end Dynamics.JointRotation.Join
