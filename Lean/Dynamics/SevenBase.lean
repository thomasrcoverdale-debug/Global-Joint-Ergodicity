import Dynamics.PlusReturn
import Dynamics.SixthTransportOccurrence

/-! # The local and global disintegrations at a fixed earlier base

The same law ρ of row parameters is sampled either through an individual
slot, or through the global. This permits the transfer of the partner
identity and its one-coordinate occurrence probabilities. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Classical InnerProductSpace
noncomputable section
namespace Dynamics.JointRotation.Join.Profiles
open Plane.Shared
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 2000

variable {U Q Y I N : Type} [MeasurableSpace U] [MeasurableSpace Q]
  [MeasurableSpace Y] [Fintype I]

structure FixedBase (ν : Measure U) (ρ : Measure Q) (κ : Kernel U Y)
    (ξ : Kernel Q (I → Y)) (e : I → Q → U) (K : I → Kernel U Q)
    (π : Kernel Q Q) (L : N → Y → ℂ) (D : N → Set U)
    (W : I → N → Set Q) (E : N → I → U → Set Q) : Prop where
  card : 3 ≤ Fintype.card I
  meas : ∀ i, Measurable (e i)
  dom : ∀ n, MeasurableSet (D n)
  event : ∀ i n, MeasurableSet (W i n)
  sets : ∀ n i, MeasurableSet {z : U × Q | z.2 ∈ E n i z.1}
  orth : OrthList ν κ D (withOne I L)
  unit : ∀ n x, ‖L n x‖ = 1
  mix : ∀ i, ρ = K i ∘ₘ ν
  point : ∀ i, ∀ᵐ t ∂ν, ∀ᵐ q ∂K i t, e i q = t
  pair : ∀ i j, i ≠ j → ∀ᵐ t ∂ν, (K i t).map (e j) = ν
  glob : ρ = π ∘ₘ ρ
  side : ∀ᵐ b ∂ρ, ∀ i, MeasurePreserving (e i) (π b) ν
  pos : ∀ᵐ t ∂ν, ∀ n, t ∈ D n → ∃ i, 0 < K i t (W i n)
  proper : ∀ᵐ q ∂ρ, (∀ i, MeasurePreserving (fun y => y i) (ξ q) (κ (e i q))) ∧
    ∀ t : Finset I, t ≠ Finset.univ →
      (ξ q).map (fun y => fun i : t => y i.val) = Measure.pi (fun i : t => κ (e i.val q))
  cover : ∀ᵐ q ∂ρ, ∀ χ, ExactProduct (ξ q) χ → ∀ i,
    LineEq (κ (e i q)) (χ i) (fun _ => 1) ∨
    ∃ n, e i q ∈ D n ∧ LineEq (κ (e i q)) (χ i) (L n)
  appear : ∀ᵐ q ∂ρ, ∀ i n, q ∈ W i n ↔
    e i q ∈ D n ∧ Appears (ξ q) i (κ (e i q)) (L n)
  binary : ∀ᵐ b ∂ρ, ∀ᵐ q ∂π b, ∀ i n, q ∈ W i n ↔
    e i q ∈ D n ∧ b ∈ E n i (e i q)
  matched : ∀ᵐ q ∂ρ, ∀ i j, i ≠ j → ∀ χ, ExactProduct (ξ q) χ → ∀ n m,
    LineEq (κ (e i q)) (χ i) (L n) → LineEq (κ (e j q)) (χ j) (L m) →
    ∀ a, E n a (e i q) =ᵐ[ρ] E m a (e j q)

namespace FixedBase
variable {ν : Measure U} {ρ : Measure Q} {κ : Kernel U Y}
    {ξ : Kernel Q (I → Y)} {e : I → Q → U} {K : I → Kernel U Q}
    {π : Kernel Q Q} {L : N → Y → ℂ} {D : N → Set U}
    {W : I → N → Set Q} {E : N → I → U → Set Q}
    (h : FixedBase ν ρ κ ξ e K π L D W E)

include h in
theorem listed :
    ∀ᵐ b ∂ρ, ∀ i, ∀ᵐ q ∂π b, ∀ v ∈ slotExact (ξ q) (κ (e i q)) i,
      (∃ c : ℂ, ⇑v =ᵐ[κ (e i q)] fun _ => c) ∨
      ∃ n, e i q ∈ D n ∧ b ∈ E n i (e i q) ∧ ∃ c : ℂ,
        ⇑v =ᵐ[κ (e i q)] fun y => c * L n y := by
  filter_upwards [h.binary,fibre_transfer h.glob (h.cover.and h.appear)] with b hb hh i
  filter_upwards [hb,hh] with q hq cq v hv
  obtain ⟨χ,ex,eq⟩ := slotExact_product hv
  rcases cq.1 χ ex i with ⟨z,_,hz⟩ | ⟨n,dn,ln⟩
  · refine Or.inl ⟨z,eq.trans ?_⟩
    simpa only [mul_one] using hz
  have hit := ((hq i n).mp ((cq.2 i n).mpr ⟨dn,χ,ex,ln.symm⟩)).2
  obtain ⟨z,_,hz⟩ := ln
  exact Or.inr ⟨n,dn,hit,z,eq.trans hz⟩
end FixedBase
end Dynamics.JointRotation.Join.Profiles
