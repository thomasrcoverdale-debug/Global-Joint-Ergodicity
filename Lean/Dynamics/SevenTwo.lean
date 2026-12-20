import Dynamics.SevenProfile

/-! # Two independent global laws over the selected earlier base -/
open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join
open Plane.Shared Saturation Saturation.Inverse Saturation.Inverse.Ordered Ordered Ordered.Regression
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 2200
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

variable {c u : (B.val.base.L 0).X → ℕ → Bool}
    {b : (B.val.base.L 1).X → ℕ → Bool}
    {L : Index o.s → (B.val.base.L 0).X → ℂ}
    {F : Index o.s → Set (ℕ → Bool)}
    {W : o.s → Index o.s → Set (B.val.base.L 1).X}
open Axis

theorem two_globals (r : o.s) (sat : Rich A.layout B)
    {P : Measure (B.val.base.L 1).X → Measure (B.val.base.L 1).X → Prop}
    (h : ∀ᵐ w ∂(B.val.base.L 2).μ, P (A.globalLaw B 1 (A.axis.row B 1 r w))
      (A.globalLaw B 1 (diagColumn B r w))) :
    ∀ᵐ z ∂(B.val.base.L 1).μ, ∀ᵐ γ ∂baseFibre A B z, ∀ᵐ β ∂baseFibre A B z,
      P (A.globalLaw B 1 γ) (A.globalLaw B 1 β) := by
  haveI : Nonempty (B.val.base.L 1).X := ⟨(ae_of_all (B.val.base.L 1).μ fun _ => trivial).exists.choose⟩
  obtain ⟨c,hc⟩ := exists_factorCode (B.val.base.L 0).μ (B.val.sub 0)
  obtain ⟨b,hb⟩ := exists_factorCode (B.val.base.L 1).μ (B.val.sub 1)
  have mp : MeasurePreserving (diagColumn B r) (B.val.base.L 2).μ (B.val.base.L 1).μ :=
    B.val.base.preserve _
  have hit := A.axis.beta_redraw_common B r sat A.closed (fun i : o.s => A.legal_empty i.property)
    hc hb (h.and (mp.quasiMeasurePreserving.ae hb.cells_eq)) (fun _ _ => rfl)
  have hd := earlier_code A B r hc
  filter_upwards [earlier_push A B r hc hb,keep_code hd.le hd.measurable hit,
    ae_inside hd.le hb.cells_eq] with z he hz ht
  filter_upwards [hz] with γ hγ
  have eg : c (slots B 0 γ r) = c (slots B 0 z r) := hγ.1
  have hγ' := hγ.2
  rw [eg] at hγ'
  filter_upwards [he.quasiMeasurePreserving.ae hγ',ht] with β hβ eq
  obtain ⟨w,ew,eb,hw,ec⟩ := hβ r r
  rw [ew] at hw
  have e : A.globalLaw B 1 (diagColumn B r w) = A.globalLaw B 1 β := by
    rw [← eb] at eq
    exact ec.symm.trans eq
  rwa [e] at hw

end Single.Failure
end Dynamics.JointRotation.Join
