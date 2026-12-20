import Dynamics.SevenCommonEligible

/-! # From the projected tuple to a measurable choice of eligible labels

Outside the local domain use the identity, since the selected section
is zero there. Wherever the coefficient survives, the section equals
the genuine representative of the chosen label on the local fibre. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Classical InnerProductSpace
noncomputable section
namespace Dynamics.JointRotation.Join.Profiles
open Plane.Shared
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 1800

variable {U Q Y I N : Type} [MeasurableSpace U] [MeasurableSpace Q]
    [MeasurableSpace Y] [Fintype I]
    {ν : Measure U} {ρ : Measure Q} {κ : Kernel U Y}
    {ξ : Kernel Q (I → Y)} {e : I → Q → U} {K : I → Kernel U Q}
    {π : Kernel Q Q} {L : N → Y → ℂ} {D : N → Set U}
    {W : I → N → Set Q} {E : N → I → U → Set Q}
    {u : Y → U} {S : Set (Set (N × U))} {P : S → Set Q}

omit [Fintype I] in
theorem commonSection_mem {t : U} (read : ∀ᵐ y ∂κ t, u y = t)
    {j : Option (N × S)} {f : Y → ℂ}
    (nz : lineCoefficient κ (commonSection u L ρ D E S j) f t ≠ 0) :
    t ∈ commonLocal ρ D E S j := by
  by_contra out
  apply nz
  apply integral_eq_zero_of_ae
  filter_upwards [commonSection_off (L := L) read out] with y hy
  rw [hy,inner_zero_left]
  rfl

namespace ProfilePartition
variable [Countable S] (part : ProfilePartition ν ρ D E S P)
    {A : Set Q}

omit [Fintype I] in
include part in
theorem local_measurable (j : Option (N × S)) : MeasurableSet (commonLocal ρ D E S j) := by
  rcases j with _|⟨n,s⟩
  · exact MeasurableSet.univ
  · exact part.domains n s

variable [Nonempty I]

def pick (j : Option (N × S)) (inc : A ≤ᵐ[ρ] commonDomain N P j) (t : U) :
    Fibre ρ D E A t :=
  if h : t ∈ commonLocal ρ D E S j then ⟨j.map Prod.fst,(part.eligible_iff A h).mpr inc⟩
  else ⟨none,trivial⟩

omit [Fintype I] in
theorem pick_val (j : Option (N × S)) (inc : A ≤ᵐ[ρ] commonDomain N P j) (t : U) :
    (part.pick j inc t).val =
      if t ∈ commonLocal ρ D E S j then j.map Prod.fst else none := by
  unfold pick
  split <;> rfl

omit [Fintype I] in
theorem pick_measurable [MeasurableSpace (Option N)]
    (j : Option (N × S)) (inc : A ≤ᵐ[ρ] commonDomain N P j) :
    Measurable (fun t => (part.pick j inc t).val) := by
  simp_rw [part.pick_val]
  exact Measurable.ite (part.local_measurable j) measurable_const measurable_const

omit [Fintype I] in
theorem pick_rep {t : U} (read : ∀ᵐ y ∂κ t, u y = t)
    (j : Option (N × S)) (inc : A ≤ᵐ[ρ] commonDomain N P j) {f : Y → ℂ}
    (nz : lineCoefficient κ (commonSection u L ρ D E S j) f t ≠ 0) :
    commonSection u L ρ D E S j =ᵐ[κ t] symbol L (part.pick j inc t).val := by
  have mem := commonSection_mem read nz
  rw [part.pick_val,if_pos mem]
  exact commonSection_symbol read mem

omit [Fintype I] in
theorem selected {J : Type} (read : ∀ᵐ t ∂ν, ∀ᵐ y ∂κ t, u y = t)
    (v : J → Option (N × S)) (inc : ∀ j, A ≤ᵐ[ρ] commonDomain N P (v j)) :
    ∀ᵐ t ∂ν, ∀ j f, lineCoefficient κ (commonSection u L ρ D E S (v j)) f t ≠ 0 →
      LineEq (κ t) (commonSection u L ρ D E S (v j)) (symbol L (part.pick (v j) (inc j) t).val) := by
  filter_upwards [read] with t ht j f nz
  exact LineEq.of_ae (part.pick_rep ht (v j) (inc j) nz)

end ProfilePartition
end Dynamics.JointRotation.Join.Profiles
