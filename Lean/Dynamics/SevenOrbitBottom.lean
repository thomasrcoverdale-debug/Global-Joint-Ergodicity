import Dynamics.SevenOrbitExact
import Dynamics.SixthLatticeNames

/-! # The common action on the actual bottom and earlier conditional laws -/
open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join
open Plane.Shared Saturation Saturation.Inverse Saturation.Inverse.Ordered Ordered Ordered.Regression
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 2200
namespace Saturation.Inverse.Ordered
variable {I Γ : Type} [Group Γ] {A : Ground I Γ} {T : A.Tests}
    (B : Obj (A.layout T)) (n : ℕ)

theorem timeArrow_fixed {K : Type} [MeasurableSpace K] [MeasurableSingletonClass K]
    {f : (B.val.base.L n).X → K} (hf : Measurable[B.val.label n] f)
    (g : Γ) (y : (B.val.base.L n).X) : f (timeArrow B n g y) = f y := by
  have e : timeArrow B n g ⁻¹' (f ⁻¹' {f y}) = timeArrow B n 1 ⁻¹' (f ⁻¹' {f y}) :=
    B.property.synchronize (i := n) (j := n) (Cut.identity n,g) (Cut.identity n,1)
      rfl _ (hf (measurableSet_singleton (f y)))
  change y ∈ timeArrow B n g ⁻¹' (f ⁻¹' {f y})
  rw [e]
  show f (timeArrow B n 1 y) = f y
  rw [timeArrow_one]

theorem timeArrow_below {H : Field A.diagram n}
    (sub : H.read B.val ≤ B.val.label n) (g : Γ) :
    ∀ᵐ w ∂(B.val.base.L n).μ, MeasurePreserving (timeArrow B n g)
      (condExpKernel (B.val.base.L n).μ (H.read B.val) w)
      (condExpKernel (B.val.base.L n).μ (H.read B.val) w) := by
  haveI : Nonempty (B.val.base.L n).X :=
    ⟨(ae_of_all (B.val.base.L n).μ (fun _ => trivial)).exists.choose⟩
  obtain ⟨d,hd⟩ := exists_factorCode (B.val.base.L n).μ (sub.trans (B.val.sub n))
  have md := hd.measurable.mono hd.le le_rfl
  have fixd := timeArrow_fixed B n (hd.measurable.mono sub le_rfl) g
  have h := cells.of_link md (timeArrow_pres B n g) measurable_id md
    (ae_of_all _ fixd) ⟨id,measurable_id,ae_of_all _ fun y => (fixd y).symm⟩
  filter_upwards [hd.cells_eq,ae_of_ae_map md.aemeasurable h] with w hw hm
  simp only [id_eq,hw] at hm
  exact hm

end Saturation.Inverse.Ordered

attribute [local instance high] Ordered.labelMeas Ordered.labelBorel Ordered.labelCompact Ordered.labelMetric
variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}
open Profiles
open scoped InnerProductSpace
open Diagonal Saturation.Inverse.Relative LocalChart
namespace Single.Failure
variable {moving : Set ι}
variable {o : Failure μ U ρ moving} [CompactSpace (Metric.closedBall (0:ℂ) o.R)]
  (A : Data μ U ρ (encode U o.hb) o.u o.s)
  (B : Obj A.layout)

theorem orbit_earlier :
    ∀ᵐ z ∂(B.val.base.L 1).μ, ∀ g,
      MeasurePreserving (timeArrow B 1 g) (baseFibre A B z) (baseFibre A B z) := by
  exact ae_all_iff.mpr (timeArrow_below B 1 (H := A.layout.earlier 0)
    (B.property.restrictLabel (A.layout.last 0 A.ref)))

variable [Nonempty (B.val.base.L 0).X] {d : (B.val.base.L 0).X → ℕ → Bool}

theorem coded_orbit (hd : FactorCode (B.val.base.L 0).μ (B.val.base.L 0).H d) :
    ∃ P : group U →* Equiv.Perm (ℕ → Bool), (∀ g, Measurable ⇑(P g)) ∧
    (∀ᵐ y ∂(B.val.base.L 0).μ, ∀ g, d (timeArrow B 0 g y) = P g (d y)) ∧
    ∀ᵐ z ∂(B.val.base.L 1).μ,
      (∀ g, MeasurePreserving (timeArrow B 0 g) (A.bottom B z) (A.bottom B z)) ∧
      (∀ g, MeasurePreserving ⇑(P g) ((A.bottom B z).map d) ((A.bottom B z).map d)) ∧
      (∀ᵐ y ∂A.bottom B z, ∀ g, d (timeArrow B 0 g y) = P g (d y)) ∧
      (∀ᵐ t ∂(A.bottom B z).map d, ∀ g, MeasurePreserving (timeArrow B 0 g)
        (cells (B.val.base.L 0).μ d t) (cells (B.val.base.L 0).μ d (P g t))) := by
  obtain ⟨P,mp,link⟩ := coded_time B 0 hd
  have md := hd.measurable.mono hd.le le_rfl
  have law := ae_all_iff.mpr (timeArrow_global B 0)
  have inside := (B.val.base.preserve (A.layout.last 0 A.ref)).quasiMeasurePreserving.ae
    (law.and (ae_inside (B.val.sub 0) link))
  refine ⟨P,mp,link,?_⟩
  filter_upwards [inside,transfer_bottom A B hd (coded_cells B 0 hd mp link)] with z hz ht
  exact ⟨hz.1,fun g => cells.side md (hz.1 g) (mp g) md
    (hz.2.mono fun _ h => h g),hz.2,ht⟩

end Single.Failure
end Dynamics.JointRotation.Join
