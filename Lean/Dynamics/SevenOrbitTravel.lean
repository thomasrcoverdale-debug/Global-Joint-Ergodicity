import Dynamics.SevenOrbitSelector
import Dynamics.SevenCommonTransport
import Dynamics.SevenOpLabels

/-! # From equivariant names on the counted law to the lattice transport -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Profiles
open Dynamics.Joint.Strip.Labels
set_option maxHeartbeats 340000
set_option synthInstance.maxSize 2000
variable {U Q Y I N H Z J : Type} [MeasurableSpace U] [MeasurableSpace Q]
  [MeasurableSpace Y] [Fintype I] [AddCommGroup Z] [AddAction Z H]
  {ν : Measure U} {ρ : Measure Q} {κ : Kernel U Y} [IsMarkovKernel κ]
  {ξ : Kernel Q (I → Y)} {e : I → Q → U} {K : I → Kernel U Q}
  {π : Kernel Q Q} {L : N → Y → ℂ} {D : N → Set U}
  {W : I → N → Set Q} {E : N → I → U → Set Q}
  {A : Set Q} {w : U × Option N → H}

theorem Motion.travel {P : U → U} {T : Y ≃ᵐ Y} {t : U}
    (h : Motion ρ κ L D E t (P t) T) (pos : 0 < ρ A) {s : Z}
    (eq : ∀ n, eligible ρ D E A t n →
      w (timeLabel ρ κ L D E A P T (t,n)) = s +ᵥ w (t,n)) :
    GroupField.Travel ρ κ L D E A pos (fun u n => w (u,n)) t (P t) T s := by
  letI := h.source.group pos
  letI := h.target.group pos
  obtain ⟨a,ha⟩ := h.transport pos
  refine ⟨h.source,h.target,h.map,a,fun l => ⟨?_,ha l⟩⟩
  have he := eq l.val l.property
  unfold timeLabel at he
  dsimp only at he
  rw [h.index_eq (a l).property (ha l)] at he
  exact he

variable [MeasurableSingletonClass U] [Countable N] [MeasurableSpace (Option N)] [MeasurableSingletonClass (Option N)] [SFinite ρ]

theorem FixedBase.travels (h : FixedBase ν ρ κ ξ e K π L D W E)
    (ha : MeasurableSet A) (pos : 0 < ρ A)
    {P : J → ℤ → U → U} {T : J → ℤ → Y ≃ᵐ Y} {shift : J → ℤ →+ Z}
    (mot : ∀ᵐ t ∂ν, ∀ j n, Motion ρ κ L D E t (P j n t) (T j n))
    (eq : ∀ᵐ z ∂Counted.law ν (domains ρ D E A), ∀ j n,
      w (timeLabel ρ κ L D E A (P j n) (T j n) z) = shift j n +ᵥ w z) :
    ∀ᵐ t ∂ν, ∀ j n, GroupField.Travel ρ κ L D E A pos (fun u l => w (u,l))
      t (P j n t) (T j n) (shift j n) := by
  have md : ∀ n, MeasurableSet (domains ρ D E A n) := eligible_measurable h.sets h.dom ha
  filter_upwards [mot,Counted.all_labels md eq] with t ht he j n
  exact (ht j n).travel pos (fun l hl => he l hl j n)

end Dynamics.JointRotation.Join.Profiles
