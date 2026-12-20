import Dynamics.SixthDichotomyEvent
import Dynamics.FourthEnumerate

/-! # A measurable event representing appearance of an arbitrary prescribed line -/
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 1600
variable {I K Q : Type} [Fintype I] [MeasurableSpace K] [MeasurableSpace Q]
  {ξ : Kernel Q (I → K)} [IsMarkovKernel ξ] {π : Measure Q}
  {η : I → Kernel Q K} [∀ i, IsMarkovKernel (η i)]

theorem exists_partner_event [StandardBorelSpace K] [StandardBorelSpace Q]
    (hk : 3 ≤ Fintype.card I) (reg : ∀ᵐ q ∂π, AllProper ξ η q) :
    ∃ E : I → Measure K → (K → ℂ) → Set Q,
      (∀ i (m : Measure K) [IsProbabilityMeasure m] f,
        Measurable f → (∀ x, ‖f x‖ = 1) → MeasurableSet (E i m f)) ∧
      ∀ᵐ q ∂π, ∀ i f, q ∈ E i (η i q) f ↔ Appears (ξ q) i (η i q) f := by
  obtain ⟨W,mw,ex,cover⟩ := enumerate_exact hk reg
  let E (i : I) (m : Measure K) (f : K → ℂ) :=
    ⋃ n, {q | LineEq m f (W n q i)}
  refine ⟨E,?_,?_⟩
  · intro i m _ f mf uf
    exact MeasurableSet.iUnion fun n =>
      measurableSet_lineEq (g := fun q => W n q i) mf uf (mw n i)
  · filter_upwards [cover] with q hq
    intro i f
    unfold E
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨n,e⟩
      exact ⟨_,ex q n,e⟩
    · rintro ⟨a,ha,ea⟩
      obtain ⟨n,en⟩ := hq a ha
      exact ⟨n,ea.trans (en i)⟩

end Dynamics.JointRotation.Join
