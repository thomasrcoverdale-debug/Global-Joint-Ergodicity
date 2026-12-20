import Dynamics.SevenPartners
import Dynamics.SevenSync

/-! # The concrete partners supply all inputs for synchronized selection -/
open MeasureTheory ProbabilityTheory Filter
open scoped Classical InnerProductSpace
noncomputable section
namespace Dynamics.JointRotation.Join.Profiles
open Plane.Shared
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 2000

variable {U Q Y I N : Type} [MeasurableSpace U] [MeasurableSpace Q]
  [MeasurableSpace Y] [Fintype I]

namespace FixedBase
variable {ν : Measure U} {ρ : Measure Q} {κ : Kernel U Y}
    {ξ : Kernel Q (I → Y)} {e : I → Q → U} {K : I → Kernel U Q}
    {π : Kernel Q Q} {L : N → Y → ℂ} {D : N → Set U}
    {W : I → N → Set Q} {E : N → I → U → Set Q}
    (h : FixedBase ν ρ κ ξ e K π L D W E)

variable [IsMarkovKernel κ] [IsMarkovKernel ξ] [IsProbabilityMeasure ρ]

variable [Countable N]

include h in
theorem occurrence_data : OccurrenceData ν ρ κ ξ e π := by
  letI : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by have := h.card; omega)
  choose j hj using fun i : I => exists_ne i
  exact ⟨N,inferInstance,D,withOne I L,K,fun i => e (j i),E,fun i n _ => W i n,
    h.orth,fun i => h.meas _,fun i => h.pair i _ (hj i).symm,h.sets,h.dom,h.pos,
    h.matching j,h.listed⟩

variable [IsProbabilityMeasure ν] [IsMarkovKernel π] [∀ i, IsMarkovKernel (K i)]

include h in
theorem synchronize : Synced ν ρ D E := by
  letI : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by have := h.card; omega)
  choose j hj using fun i : I => exists_ne i
  exact synchronized (Classical.arbitrary I) h.side K (fun i => e (j i))
    (fun i => h.meas _) (fun i => h.pair i _ (hj i).symm) h.sets h.dom (fun i n _ => W i n)
    h.pos (h.matching j) h.positive_events h.global_partners

end FixedBase
end Dynamics.JointRotation.Join.Profiles
