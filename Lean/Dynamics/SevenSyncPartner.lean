import Dynamics.FifthTransportProfile
import Dynamics.SevenLiftPartner
import Dynamics.SixthTransportOccurrence

/-! # A nonconstant listed line has a listed partner in every other position -/
open MeasureTheory ProbabilityTheory Filter
open scoped Classical InnerProductSpace
noncomputable section
namespace Dynamics.JointRotation.Join.Profiles
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 1500

variable {I N U B Y : Type} [Fintype I] [MeasurableSpace U] [MeasurableSpace B]
  [MeasurableSpace Y] {κ : Kernel U Y} [IsMarkovKernel κ] {ρ : Measure B}
  {ξ : Measure (I → Y)} [IsProbabilityMeasure ξ] {L : N → Y → ℂ}
  {D : N → Set U} {E : N → I → U → Set B}

theorem named_partner (e : I → U) (card : 3 ≤ Fintype.card I)
    (marg : ∀ i, MeasurePreserving (fun y => y i) ξ (κ (e i)))
    (proper : ∀ t : Finset I, t ≠ Finset.univ →
      ξ.map (fun y => fun i : t => y i.val) = Measure.pi (fun i : t => κ (e i.val)))
    (cover : ∀ χ, ExactProduct ξ χ → ∀ j, LineEq (κ (e j)) (χ j) (fun _ => 1) ∨
      ∃ m, e j ∈ D m ∧ LineEq (κ (e j)) (χ j) (L m))
    (matchings : ∀ i j, i ≠ j → ∀ χ, ExactProduct ξ χ → ∀ n m,
      LineEq (κ (e i)) (χ i) (L n) → LineEq (κ (e j)) (χ j) (L m) →
      ∀ a, E n a (e i) =ᵐ[ρ] E m a (e j))
    (i j : I) (n : N) (dn : e i ∈ D n)
    (orth : (∫ y, ⟪(1:ℂ),L n y⟫_ℂ ∂κ (e i)) = 0)
    (hit : Appears ξ i (κ (e i)) (L n)) :
    ∃ m, e j ∈ D m ∧ Appears ξ j (κ (e j)) (L m) ∧ ∀ a, E m a (e j) =ᵐ[ρ] E n a (e i) := by
  by_cases ij : i = j
  · subst j
    exact ⟨n,dn,hit,fun _ => EventuallyEq.rfl⟩
  obtain ⟨χ,hχ,hi⟩ := hit
  have nc : ¬ LineEq (κ (e i)) (χ i) (fun _ => 1) := by
    intro h
    exact (hi.trans h).symm.overlap (fun _ => norm_one) orth
  obtain ⟨m,dm,hm⟩ := (cover χ hχ j).resolve_left
    (hχ.all_nonconstant (η := fun a => κ (e a)) card marg proper nc j)
  exact ⟨m,dm,⟨χ,hχ,hm.symm⟩,fun a => (matchings i j ij χ hχ n m hi.symm hm a).symm⟩

end Dynamics.JointRotation.Join.Profiles
