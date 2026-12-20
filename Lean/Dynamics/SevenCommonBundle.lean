import Dynamics.SevenCommonPick
import Dynamics.SevenSyncGroup
import Dynamics.FourthTransport

/-! # A total field of groups for the common sections

Use the eligible indices with their actual group law on a measurable set
of full measure, and a trivial group elsewhere.  Reading an index back
into the countable list is measurable even across the exceptional set. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Classical InnerProductSpace
noncomputable section
namespace Dynamics.JointRotation.Join.Profiles
open Dynamics.Joint.Strip Dynamics.Joint.Strip.Labels
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 1800

variable {U Q Y I N : Type} [MeasurableSpace U] [MeasurableSpace Q] [MeasurableSpace Y]
    {ν : Measure U} {ρ : Measure Q} {κ : Kernel U Y}
    {L : N → Y → ℂ} {D : N → Set U} {E : N → I → U → Set Q}
    {A : Set Q} {t : U}

structure Bundle (ρ : Measure Q) (D : N → Set U) (E : N → I → U → Set Q) (A : Set Q) (t : U) where
  G : Type
  [group : AddCommGroup G]
  decode : G → Fibre ρ D E A t
  encode : Fibre ρ D E A t → G
  left : Function.LeftInverse encode decode
  zero : (decode 0).val = none

attribute [instance] Bundle.group

variable [Fintype I] [IsMarkovKernel κ]
def Bundle.Exact (b : Bundle ρ D E A t) (κ : Kernel U Y) [IsMarkovKernel κ] (L : N → Y → ℂ)
    (pos : 0 < ρ A) : Prop :=
  ∃ g : LocalSystem ρ κ L D E t, letI := g.group pos
    ∃ e : b.G ≃+ Fibre ρ D E A t, ∀ l, e l = b.decode l

structure GroupField (ν : Measure U) (ρ : Measure Q) (κ : Kernel U Y) [IsMarkovKernel κ]
    (L : N → Y → ℂ) (D : N → Set U) (E : N → I → U → Set Q)
    (A : Set Q) (pos : 0 < ρ A) where
  fibre : ∀ t, Bundle ρ D E A t
  core : Set U
  meas : MeasurableSet core
  full : ∀ᵐ t ∂ν, t ∈ core
  good : ∀ t ∈ core, (fibre t).Exact κ L pos
  off : ∀ t ∉ core, ∀ l, ((fibre t).decode l).val = none

namespace GroupField
variable {pos : 0 < ρ A} (b : GroupField ν ρ κ L D E A pos)

theorem exists_of_system (pos : 0 < ρ A)
    (sys : ∀ᵐ t ∂ν, LocalSystem ρ κ L D E t) :
    Nonempty (GroupField ν ρ κ L D E A pos) := by
  obtain ⟨M,sub,mM,nM⟩ := exists_measurable_superset_of_null (ae_iff.mp sys)
  have law (t : U) (ht : t ∉ M) : LocalSystem ρ κ L D E t :=
    by_contra fun bad => ht (sub bad)
  have make (t : U) : ∃ b : Bundle ρ D E A t,
      (t ∉ M → b.Exact κ L pos) ∧ (t ∈ M → ∀ l, (b.decode l).val = none) := by
    by_cases ht : t ∈ M
    · exact ⟨⟨Unit,fun _ => ⟨none,trivial⟩,fun _ => (),fun _ => rfl,rfl⟩,
        fun h => (h ht).elim, fun _ _ => rfl⟩
    · let g := law t ht
      letI := g.group pos
      exact ⟨⟨Fibre ρ D E A t,id,id,fun _ => rfl,g.zero_val pos⟩,
        fun _ => ⟨g,AddEquiv.refl _,fun _ => rfl⟩,fun h => (ht h).elim⟩
  choose B hb using make
  exact ⟨⟨B,Mᶜ,mM.compl,ae_iff.mpr (by simpa using nM),
    fun t ht => (hb t).1 ht,fun t ht => (hb t).2 (by simpa using ht)⟩⟩

theorem exact_ae :
    ∀ᵐ t ∂ν, (b.fibre t).Exact κ L pos := b.full.mono b.good

theorem right (ht : t ∈ b.core) (l : Fibre ρ D E A t) :
    (b.fibre t).decode ((b.fibre t).encode l) = l := by
  obtain ⟨g,e,he⟩ := b.good t ht
  letI := g.group pos
  have sur : Function.Surjective (b.fibre t).decode := by
    rw [← funext he]
    exact e.surjective
  obtain ⟨i,rfl⟩ := sur l
  rw [(b.fibre t).left i]

theorem iso (ht : t ∈ b.core) (g : LocalSystem ρ κ L D E t) :
    letI := g.group pos
    ∃ e : (b.fibre t).G ≃+ Fibre ρ D E A t, ∀ l, e l = (b.fibre t).decode l := by
  obtain ⟨_,he⟩ := b.good t ht
  exact he

end GroupField
end Dynamics.JointRotation.Join.Profiles
