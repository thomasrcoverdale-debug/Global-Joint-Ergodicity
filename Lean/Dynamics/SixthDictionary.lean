import Dynamics.SixthRawList
import Dynamics.SixthTransportPrune

/-! # One local dictionary shared across all positions -/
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
open Profiles

structure Dictionary (π : Measure Q) (ν : Measure T) (k : I → Kernel T Q)
    (κ : Kernel T K) (ξ : Kernel Q (I → K)) (e : I → Q → T)
    (L : Index I → K → ℂ) (D : Index I → Set T) (E : Index I → Set Q) : Prop where
  domain : ∀ n, MeasurableSet (D n)
  event : ∀ n, MeasurableSet (E n)
  meas : ∀ n, Measurable (L n)
  unit : ∀ n y, ‖L n y‖ = 1
  ortho : OrthList ν κ D (withOne I L)
  positive : ∀ n t, t ∈ D n → 0 < k n.1 t (E n)
  occ : ∀ n, ∀ᵐ t ∂ν, ∀ᵐ p ∂k n.1 t, p ∈ E n → Appears (ξ p) n.1 (κ t) (L n)
  cover : ∀ᵐ p ∂π, ∀ a, ExactProduct (ξ p) a → ∀ i,
    LineEq (κ (e i p)) (a i) (fun _ => 1) ∨
    ∃ n, e i p ∈ D n ∧ LineEq (κ (e i p)) (a i) (L n)

variable (h : DrawSystem π ν k κ ξ η e u)

include h in
theorem DrawSystem.dictionary [StandardBorelSpace Q] [StandardBorelSpace K]
    (hk : 3 ≤ Fintype.card I) (reg : ∀ᵐ p ∂π, AllProper ξ η p) :
    ∃ L D E, Dictionary π ν k κ ξ e L D E := by
  obtain ⟨L,E,r⟩ := h.candidates hk reg
  let F := fun n : Index I => {t | 0 < k n.1 t (E n)}
  have mf (n) : MeasurableSet (F n) :=
    measurableSet_lt measurable_const ((k n.1).measurable_coe (r.domain n))
  have pair : ∀ᵐ t ∂ν, ∀ n m, t ∈ F n → t ∈ F m →
      (∫ y, ⟪L n y,L m y⟫_ℂ ∂κ t) = 0 ∨ LineEq (κ t) (L m) (L n) := by
    refine ae_all_iff.mpr fun n => ae_all_iff.mpr fun m => ?_
    filter_upwards [r.occ n,r.occ m,h.cross n.1 m.1] with t hn hm hc np mp
    obtain ⟨p,pe,hp,hc'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (show k n.1 t (E n) ≠ 0 from ne_of_gt np) (ae_restrict_of_ae (hn.and hc))
    obtain ⟨q,qe,hq,hc''⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (show k m.1 t (E m) ≠ 0 from ne_of_gt mp) (ae_restrict_of_ae (hm.and hc'))
    exact hc'' _ _ (hp pe) (hq qe)
  have one : ∀ᵐ t ∂ν, ∀ n, t ∈ F n →
      (∫ y, ⟪(1:ℂ),L n y⟫_ℂ ∂κ t) = 0 ∨ LineEq (κ t) (L n) (fun _ => 1) := by
    refine ae_all_iff.mpr fun n => ?_
    filter_upwards [r.occ n,h.cross n.1 n.1] with t hn hc np
    obtain ⟨p,hp⟩ := hc.exists
    obtain ⟨q,qe,hq,hc'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (show k n.1 t (E n) ≠ 0 from ne_of_gt np) (ae_restrict_of_ae (hn.and hp))
    exact hc' (fun _ => 1) _ ⟨fun _ _ => 1,
      ⟨fun _ => measurable_const,by simp,1,norm_one,by simp⟩,LineEq.refl⟩ (hq qe)
  obtain ⟨D,md,sub,ort,pr⟩ := prune_local I mf r.meas r.unit pair one
  refine ⟨L,D,E,md,r.domain,r.meas,r.unit,ort,fun n _ ht => sub n ht,r.occ,?_⟩
  filter_upwards [r.cover,ae_all_iff.mpr (fun i => (h.maps i).quasiMeasurePreserving.ae pr)]
    with p hp pp
  intro a ha i
  obtain ⟨n,pos,eq⟩ := hp a ha i
  rcases pp i n pos with c|⟨m,hm,mn⟩
  · exact .inl (eq.trans c)
  · exact .inr ⟨m,hm,eq.trans mn⟩

end Dynamics.JointRotation.Join.LocalChart
