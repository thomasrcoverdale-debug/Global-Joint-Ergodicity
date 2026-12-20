import Dynamics.SevenOpShifted
import Dynamics.SevenFromShifted
import Dynamics.SevenSyncFactor

/-! # Constructing the isometric names from a parameter square

Condition only the global measure. Use its domination by a fixed
multiple of the original measure, and transfer back after realizing
the counted edges. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal
noncomputable section
namespace Dynamics.JointRotation.Join.Profiles.FixedBase
open Dynamics.Joint.Strip.Labels Dynamics.Joint.Support
set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 2400

variable {U Q Y I N Ω R : Type} [MeasurableSpace U] [MeasurableSpace Q]
  [MeasurableSpace Y] [MeasurableSpace Ω] [MeasurableSpace R] [Fintype I]
  {ν : Measure U} {ρ : Measure Q} {κ : Kernel U Y}
  {ξ : Kernel Q (I → Y)} {e : I → Q → U} {K : I → Kernel U Q}
  {π : Kernel Q Q} {L : N → Y → ℂ} {D : N → Set U}
  {W : I → N → Set Q} {E : N → I → U → Set Q}
  {A : Set Q} [IsMarkovKernel ξ]
  [Countable N] [MeasurableSpace (Option N)] [MeasurableSingletonClass (Option N)]
  [StandardBorelSpace U] [StandardBorelSpace Q] [Nonempty Q]
  [IsProbabilityMeasure ρ] [IsMarkovKernel π]
  (h : FixedBase ν ρ κ ξ e K π L D W E) (ha : MeasurableSet A)

variable {Γ : Type} [AddCommGroup Γ] [Countable Γ] {F : Γ → U → U} {T : Γ → Y ≃ᵐ Y}
    [IsMarkovKernel κ] [IsProbabilityMeasure ν]
    {S : Set (Set (N × U))} [Countable S] {P : S → Set Q}
    {C : Q → R} [Nonempty U]

local instance : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩

theorem from_grid (part : ProfilePartition ν ρ D E S P) (pos : 0 < ρ A)
    (mC : Measurable C)
    (me : ∀ i, Measurable[MeasurableSpace.comap C inferInstance] (e i))
    (mx : Measurable[MeasurableSpace.comap C inferInstance] ⇑ξ)
    {p q : I → Ω → Q}
    (grid : ∀ᵐ b ∂ρ, ∀ᵐ t ∂ρ, GridLaw ξ h.meas mC p q (π t) (π b))
    (law : let M := Counted.law ν (domains ρ D E A)
      let σ := fun g => timeLabel ρ κ L D E A (F g) (T g)
      (∀ g, MeasurePreserving (σ g) M M) ∧ (∀ᵐ z ∂M, σ 0 z = z) ∧
      (∀ g k, ∀ᵐ z ∂M, σ (g+k) z = σ g (σ k z)) ∧
      ∀ g, ∀ᵐ b ∂ρ, b ∈ A → ∀ i j,
        (M ⊗ₘ atGlobal (h.step ha i j) b).map (Prod.map (σ g) (σ g)) =
          M ⊗ₘ atGlobal (h.step ha i j) b) :
    Realized ν ρ κ ξ e π L D E A F T := by
  let H := Counted.Space ν (domains ρ D E A)
  letI : MeasurableSpace H := borel H
  letI : BorelSpace H := ⟨rfl⟩
  letI : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by have := h.card; omega)
  obtain ⟨i,j,ne⟩ := exists_pair_ne I
  haveI : IsProbabilityMeasure (ProbabilityTheory.cond ρ A) :=
    ProbabilityTheory.cond_isProbabilityMeasure pos.ne'
  have bound : ProbabilityTheory.cond ρ A ≤ (ρ A)⁻¹ • ρ := by
    apply Measure.le_iff.mpr
    intro s _
    rw [ProbabilityTheory.cond,Measure.smul_apply,Measure.smul_apply]
    exact mul_le_mul_left' (Measure.restrict_le_self s) _
  exact realize ha ⟨(i,j),ne⟩ (h.shifted ha part (ENNReal.inv_ne_top.mpr pos.ne') bound
    (ProbabilityTheory.ae_cond_mem ha) mC (h.target_factor C me mx ha)
    (grid.mono fun _ hb _ => hb.mono fun _ ht _ => ht)
    ⟨law.1,law.2.1,law.2.2.1⟩ law.2.2.2)

end Dynamics.JointRotation.Join.Profiles.FixedBase
