import Dynamics.SixthDrawSystem

/-! # Local representatives from conditional code agreement -/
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

variable (h : DrawSystem π ν k κ ξ η e u)

omit [IsMarkovKernel ξ] [∀ i, IsMarkovKernel (η i)] in
include h in
theorem DrawSystem.label (i : I) (j : I → ℕ) {F : ℕ → K → ℂ}
    (hf : ∀ n, BM (F n)) {c : Q → I → ℕ → ℕ} (mc : Measurable c)
    {E : Set Q} (he : MeasurableSet E) (chart : ∀ p ∈ E, ChartRel ξ η F j p (c p)) :
    ∃ L : K → ℂ, Measurable L ∧ (∀ x, ‖L x‖ = 1) ∧
      ∀ᵐ p ∂π, p ∈ E → 0 < k i (e i p) E ∧ decode F (c p i) =ᵐ[η i p] L := by
  have side : ∀ᵐ t ∂ν, ∀ᵐ p ∂k i t, η i p = κ t := by
    filter_upwards [h.point i,fibre_transfer (h.mix i) (h.marg i)] with t ht hs
    filter_upwards [ht,hs] with p hp hq
    rw [hq,hp]
  have same : ∀ᵐ t ∂ν, ∀ᵐ p ∂k i t, ∀ᵐ q ∂k i t, p ∈ E → q ∈ E → c p i = c q i := by
    filter_upwards [side,h.cross i i] with t hs ht
    filter_upwards [hs,ht] with p ep hp
    filter_upwards [hs,hp] with q eq hq pe qe
    have a := chart p pe
    have b := chart q qe
    have ca := a.2 i
    have cb := b.2 i
    rw [ep] at ca
    rw [eq] at cb
    apply ca.2.unique cb.2
    apply phaseChart_unique hf (a.1.1 i) (a.1.2.1 i) (b.1.1 i) (b.1.2.1 i) ca.1 cb.1
    exact hq _ _ ⟨_,a.1,LineEq.refl⟩ ⟨_,b.1,LineEq.refl⟩
  have mi : Measurable (fun p => c p i) := (measurable_pi_apply i).comp mc
  obtain ⟨b,mb,hb⟩ := descend mi he same
  have me := (h.maps i).measurable
  have good : ∀ᵐ p ∂π, p ∈ E → 0 < k i (e i p) E ∧ b (e i p) = c p i := by
    have eq : MeasurableSet {p | b (e i p) = c p i} := by
      simp only [funext_iff,Set.setOf_forall]
      exact MeasurableSet.iInter fun n => measurableSet_eq_fun_of_countable
        ((measurable_pi_apply n).comp (mb.comp me)) ((measurable_pi_apply n).comp mi)
    have pos : MeasurableSet {p | 0 < k i (e i p) E} :=
      measurableSet_lt measurable_const (((k i).measurable_coe he).comp me)
    rw [h.mix i,Measure.comp_eq_comp_const_apply]
    apply Kernel.ae_comp_of_ae_ae
    · simp only [imp_iff_not_or,Set.setOf_or,Set.setOf_and]
      exact he.compl.union (pos.inter eq)
    change ∀ᵐ t ∂ν, ∀ᵐ p ∂k i t, _
    filter_upwards [h.point i,hb] with t ht hb'
    filter_upwards [ht,hb'] with p hp hz ep
    rw [hp]
    exact hz ep
  refine ⟨fun x => decode F (b (u x)) x,(decode_meas hf).comp
    ((mb.comp h.lower).prodMk measurable_id),fun _ => decode_unit _ _ _,?_⟩
  filter_upwards [good,h.marg i,(h.maps i).quasiMeasurePreserving.ae h.read] with p hp eq ur pe
  obtain ⟨pos,ec⟩ := hp pe
  refine ⟨pos,?_⟩
  rw [eq,← ec]
  filter_upwards [ur] with y hy
  rw [hy]

end Dynamics.JointRotation.Join.LocalChart
