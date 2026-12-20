import Dynamics.SevenTwo

/-! # Interchanging the two global draws without assuming a measurable predicate -/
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

/-- Only a measurable conull subset of the requested property needs to
be interchanged. Disintegrating on the pair of codes supplies it. -/
theorem image_core {V W : Type} [MeasurableSpace V] [MeasurableSpace W]
    [StandardBorelSpace V] [StandardBorelSpace W]
    {η : Measure V} [IsProbabilityMeasure η] {f : V → W} (mf : Measurable f)
    {P : W → Prop} (h : ∀ᵐ v ∂η, P (f v)) :
    ∃ S : Set W, MeasurableSet S ∧ (∀ᵐ v ∂η, f v ∈ S) ∧ ∀ w ∈ S, P w := by
  haveI : Nonempty V := ⟨h.exists.choose⟩
  have hx : ∀ᵐ w ∂η.map f, P w := by
    rw [cells.mixture (η := η) mf] at h
    filter_upwards [cells.read (η := η) mf,Measure.ae_ae_of_ae_comp h] with w read good
    obtain ⟨v,hv,p⟩ := (read.and good).exists
    rwa [← hv]
  obtain ⟨M,sub,mM,nM⟩ := exists_measurable_superset_of_null (ae_iff.mp hx)
  have full : ∀ᵐ w ∂η.map f, w ∈ Mᶜ := ae_iff.mpr (by simpa using nM)
  exact ⟨Mᶜ,mM.compl,ae_of_ae_map mf.aemeasurable full,fun _ hw => by_contra fun bad => hw (sub bad)⟩

theorem global_pair (r : o.s) (sat : Rich A.layout B)
    {P : Measure (B.val.base.L 1).X → Measure (B.val.base.L 1).X → Prop}
    (h : ∀ᵐ w ∂(B.val.base.L 2).μ, P (A.globalLaw B 1 (A.axis.row B 1 r w))
      (A.globalLaw B 1 (diagColumn B r w))) :
    ∀ᵐ z ∂(B.val.base.L 1).μ, ∀ᵐ β ∂baseFibre A B z, ∀ᵐ γ ∂baseFibre A B z,
      P (A.globalLaw B 1 γ) (A.globalLaw B 1 β) := by
  haveI : Nonempty (B.val.base.L 1).X := ⟨(ae_of_all (B.val.base.L 1).μ fun _ => trivial).exists.choose⟩
  obtain ⟨c,hc⟩ := exists_factorCode (B.val.base.L 0).μ (B.val.sub 0)
  obtain ⟨b,hb⟩ := exists_factorCode (B.val.base.L 1).μ (B.val.sub 1)
  have mp : MeasurePreserving (diagColumn B r) (B.val.base.L 2).μ (B.val.base.L 1).μ :=
    B.val.base.preserve _
  have mq : MeasurePreserving (A.axis.row B 1 r) (B.val.base.L 2).μ (B.val.base.L 1).μ :=
    B.val.base.preserve _
  have mb := hb.measurable.mono hb.le le_rfl
  let K := cells (B.val.base.L 1).μ b
  obtain ⟨S,mS,good,ok⟩ := image_core ((mb.comp mq.measurable).prodMk (mb.comp mp.measurable))
    (η := (B.val.base.L 2).μ) (P := fun p => P (K p.1) (K p.2)) (by
      filter_upwards [h,mq.quasiMeasurePreserving.ae hb.cells_eq,mp.quasiMeasurePreserving.ae hb.cells_eq]
        with w hw h1 h2
      change P (K (b (A.axis.row B 1 r w))) (K (b (diagColumn B r w)))
      unfold K
      rw [h1,h2]
      exact hw)
  have hit := A.axis.beta_redraw_common B r sat A.closed (fun i : o.s => A.legal_empty i.property)
    hc hb good (fun _ _ => rfl)
  have hd := earlier_code A B r hc
  filter_upwards [earlier_push A B r hc hb,keep_code hd.le hd.measurable hit,
    ae_inside hd.le hb.cells_eq] with z he hz ht
  have both : ∀ᵐ γ ∂baseFibre A B z, ∀ᵐ β ∂baseFibre A B z, (b γ,b β) ∈ S := by
    filter_upwards [hz] with γ hγ
    have eg : c (slots B 0 γ r) = c (slots B 0 z r) := hγ.1
    have hγ' := hγ.2
    rw [eg] at hγ'
    filter_upwards [he.quasiMeasurePreserving.ae hγ'] with β hβ
    obtain ⟨w,ew,eb,hw⟩ := hβ r r
    change (b (A.axis.row B 1 r w),b (diagColumn B r w)) ∈ S at hw
    rwa [ew,eb] at hw
  have rev := (Measure.ae_ae_comm (p := fun γ β => (b γ,b β) ∈ S) ((mb.prodMap mb) mS)).mp both
  filter_upwards [rev,ht] with β hb' eb
  filter_upwards [hb',ht] with γ hγ eg
  have hw := ok _ hγ
  change P (K (b γ)) (K (b β)) at hw
  unfold K at hw
  rw [eg,eb] at hw
  exact hw

end Single.Failure
end Dynamics.JointRotation.Join
