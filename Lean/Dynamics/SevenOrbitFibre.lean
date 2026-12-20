import Dynamics.SevenOrbitLevel

/-! # Equivariance of the conditional cell law and the full tuple law -/
open MeasureTheory ProbabilityTheory Filter
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Ordered
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 1700
variable {I Γ : Type} [Group Γ] [Countable Γ] {A : Ground I Γ} {T : A.Tests}
    (B : Obj (A.layout T)) (n : ℕ)

theorem coded_cells [Nonempty (B.val.base.L n).X] {d : (B.val.base.L n).X → ℕ → Bool}
    (hd : FactorCode (B.val.base.L n).μ (B.val.base.L n).H d)
    {P : Γ →* Equiv.Perm (ℕ → Bool)} (mp : ∀ g, Measurable ⇑(P g))
    (link : ∀ᵐ y ∂(B.val.base.L n).μ, ∀ g, d (timeArrow B n g y) = P g (d y)) :
    ∀ᵐ t ∂(B.val.base.L n).μ.map d, ∀ g, MeasurePreserving (timeArrow B n g)
      (cells (B.val.base.L n).μ d t) (cells (B.val.base.L n).μ d (P g t)) := by
  have md := hd.measurable.mono hd.le le_rfl
  refine ae_all_iff.mpr fun g => cells.of_link md (timeArrow_pres B n g)
    (mp g) md (link.mono fun _ h => h g) ⟨_,mp g⁻¹,?_⟩
  filter_upwards [link] with y hy
  rw [hy,map_inv,Equiv.Perm.inv_apply_self]

theorem timeArrow_posterior :
    ∀ᵐ y ∂(B.val.base.L n).μ, ∀ g, MeasurePreserving (timeArrow B n g)
      ((B.val.base.L n).posterior y) ((B.val.base.L n).posterior (timeArrow B n g y)) := by
  haveI : Nonempty (B.val.base.L n).X :=
    ⟨(ae_of_all (B.val.base.L n).μ (fun _ => trivial)).exists.choose⟩
  obtain ⟨d,hd⟩ := exists_factorCode (B.val.base.L n).μ (B.val.base.L n).sub
  obtain ⟨P,mp,link⟩ := coded_time B n hd
  have law := ae_of_ae_map (hd.measurable.mono hd.le le_rfl).aemeasurable
    (coded_cells B n hd mp link)
  have read (g : Γ) := (timeArrow_pres B n g).quasiMeasurePreserving.ae hd.cells_eq
  filter_upwards [hd.cells_eq,link,law,ae_all_iff.mpr read] with y hy he hm hr g
  have h := hm g
  rw [← he g,hy,hr g] at h
  exact h

def timeTuple (g : Γ) (y : (A.layout T).support → (B.val.base.L 0).X) :=
  fun i => timeArrow B 0 g (y i)

omit [Countable Γ] in
theorem timeTuple_meas (g : Γ) : Measurable (timeTuple B g) :=
  measurable_pi_lambda _ fun i => (timeArrow_pres B 0 g).measurable.comp (measurable_pi_apply i)

theorem timeArrow_joint :
    ∀ᵐ p ∂(B.val.base.L 1).μ, ∀ g, MeasurePreserving (timeTuple B g)
      (joint B 0 p) (joint B 0 (timeArrow B 1 g p)) := by
  filter_upwards [timeArrow_posterior B 1] with p hp g
  refine ⟨timeTuple_meas B g,?_⟩
  have eq : timeTuple B g ∘ slots B 0 = slots B 0 ∘ timeArrow B 1 g :=
    funext fun q => funext fun j => (timeArrow_slots B g q j).symm
  have hm : ((B.val.base.L 1).posterior (timeArrow B 1 g p)).map (slots B 0) =
      ((B.val.base.L 1).posterior p).map (slots B 0 ∘ timeArrow B 1 g) := by
    rw [← (hp g).map_eq,Measure.map_map (slots_meas B 0) (hp g).measurable]
  rw [joint_map,joint_map,Measure.map_map (timeTuple_meas B g) (slots_meas B 0),eq]
  exact hm.symm

theorem timeArrow_local :
    ∀ᵐ p ∂(B.val.base.L 1).μ, ∀ i g, MeasurePreserving (timeArrow B 0 g)
      (localCell B 0 i p) (localCell B 0 i (timeArrow B 1 g p)) := by
  refine ae_all_iff.mpr fun i => ?_
  have hp := (B.val.base.preserve ((A.layout T).last 0 i)).quasiMeasurePreserving.ae
    (timeArrow_posterior B 0)
  filter_upwards [hp] with p h g
  change MeasurePreserving _ ((B.val.base.L 0).posterior (slots B 0 p i))
    ((B.val.base.L 0).posterior (slots B 0 (timeArrow B 1 g p) i))
  rw [timeArrow_slots]
  exact h g

end Dynamics.JointRotation.Join.Saturation.Inverse.Ordered
