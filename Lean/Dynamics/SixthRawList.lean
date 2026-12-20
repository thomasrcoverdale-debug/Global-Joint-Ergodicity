import Dynamics.SixthLabel
/-! # All local candidates, their positive occurrence events and coverage -/
open MeasureTheory ProbabilityTheory Filter
open scoped Classical InnerProductSpace
noncomputable section
namespace Dynamics.JointRotation.Join.LocalChart
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 1800
variable {T Q K I : Type} [MeasurableSpace T] [StandardBorelSpace T]
    [MeasurableSpace Q] [MeasurableSpace K] [Fintype I]
    {ν : Measure T} {π : Measure Q} {k : I → Kernel T Q} [∀ i, IsMarkovKernel (k i)]
    {κ : Kernel T K} [IsMarkovKernel κ] {ξ : Kernel Q (I → K)} [IsMarkovKernel ξ]
    {η : I → Kernel Q K} [∀ i, IsMarkovKernel (η i)] {e : I → Q → T} {u : K → T}
abbrev Index (I : Type) := I × (I → ℕ)

structure Candidates (π : Measure Q) (ν : Measure T) (k : I → Kernel T Q)
    (κ : Kernel T K) (ξ : Kernel Q (I → K)) (e : I → Q → T)
    (L : Index I → K → ℂ) (E : Index I → Set Q) : Prop where
  meas : ∀ n, Measurable (L n)
  unit : ∀ n y, ‖L n y‖ = 1
  domain : ∀ n, MeasurableSet (E n)
  occ : ∀ n, ∀ᵐ t ∂ν, ∀ᵐ p ∂k n.1 t, p ∈ E n → Appears (ξ p) n.1 (κ t) (L n)
  cover : ∀ᵐ p ∂π, ∀ a, ExactProduct (ξ p) a → ∀ i,
    ∃ n : Index I, 0 < k n.1 (e i p) (E n) ∧ LineEq (κ (e i p)) (a i) (L n)

variable (h : DrawSystem π ν k κ ξ η e u)
include h in
theorem DrawSystem.candidates [StandardBorelSpace Q] [StandardBorelSpace K]
    (hk : 3 ≤ Fintype.card I) (reg : ∀ᵐ p ∂π, AllProper ξ η p) :
    ∃ L E, Candidates π ν k κ ξ e L E := by
  obtain ⟨F,c,E,hf,mc,he,chart,cover⟩ := charts hk reg
  choose L ml ul good using fun n : Index I =>
    h.label n.1 n.2 hf (mc n.2) (he n.2) (chart n.2)
  refine ⟨L,fun n => E n.2,ml,ul,fun n => he n.2,?_,?_⟩
  · intro n
    filter_upwards [fibre_transfer (h.mix n.1) (good n),h.point n.1,
      fibre_transfer (h.mix n.1) (h.marg n.1)] with t ht he' hm
    filter_upwards [ht,he',hm] with p hp hp' hη ep
    rw [hp'] at hη
    rw [← hη]
    exact ⟨_,(chart n.2 p ep).1,LineEq.of_ae (hp ep).2.symm⟩
  · filter_upwards [cover,ae_all_iff.mpr good,ae_all_iff.mpr h.marg] with p hp pg hm
    intro a ha i
    obtain ⟨j,ej,hj⟩ := hp a ha
    obtain ⟨pos,eq⟩ := pg (i,j) ej
    refine ⟨(i,j),pos,?_⟩
    rw [← hm i]
    exact (hj i).trans (LineEq.of_ae eq)

end Dynamics.JointRotation.Join.LocalChart
