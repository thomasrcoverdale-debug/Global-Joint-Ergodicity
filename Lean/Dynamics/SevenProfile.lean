import Dynamics.PlusReturn

/-! # Matched incidence on the actual earlier-base fibres

Read the common conditional global distribution as the pushforward of
the earlier-base conditional law. This lets a pair of partners compare
profile events on that entire fibre, even when the profile chosen
depends on the local lower code. -/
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

theorem earlier_code (r : o.s) (hc : FactorCode (B.val.base.L 0).μ (B.val.label 0) c) :
    FactorCode (B.val.base.L 1).μ ((A.layout.earlier 0).read B.val) (lower B r c) := by
  rw [← B.property.common 0 r]
  exact hc.pull_code (B.val.base.preserve (A.layout.last 0 r))

theorem earlier_push (r : o.s) (hc : FactorCode (B.val.base.L 0).μ (B.val.label 0) c)
    (hb : FactorCode (B.val.base.L 1).μ (B.val.label 1) b) :
    ∀ᵐ z ∂(B.val.base.L 1).μ, MeasurePreserving b (baseFibre A B z)
      (((B.val.base.L 1).μ.map (fun p => (c (slots B 0 p r), b p))).condKernel
        (c (slots B 0 z r))) := by
  haveI : Nonempty (B.val.base.L 1).X :=
    ⟨(ae_of_all (B.val.base.L 1).μ fun _ => trivial).exists.choose⟩
  have hd := earlier_code A B r hc
  have md := hd.measurable.mono hd.le le_rfl
  have mb := hb.measurable.mono hb.le le_rfl
  have link : ∀ᵐ t ∂(B.val.base.L 1).μ.map (lower B r c),
      MeasurePreserving b (cells (B.val.base.L 1).μ (lower B r c) t)
        (((B.val.base.L 1).μ.map (fun p => (c (slots B 0 p r), b p))).condKernel t) := by
    apply cells.of_given md mb measurable_id
    exact Stable.given md.comap_le mb (Measurable.of_comap_le le_rfl)
      (fun _ _ => EventuallyEq.rfl)
  filter_upwards [hd.cells_eq,ae_of_ae_map md.aemeasurable link] with z hz hs
  rw [hz] at hs
  exact hs

theorem fibre_profiles (r : o.s) (hc : FactorCode (B.val.base.L 0).μ (B.val.label 0) c)
    (hb : FactorCode (B.val.base.L 1).μ (B.val.label 1) b)
    (matched : Matched B r u c b L F W) :
    ∃ H : Index o.s → o.s → (ℕ → Bool) → Set (B.val.base.L 1).X,
      (∀ n i, MeasurableSet {z : (ℕ → Bool) × (B.val.base.L 1).X | z.2 ∈ H n i z.1}) ∧
      ∀ᵐ z ∂(B.val.base.L 1).μ,
        (∀ᵐ p ∂baseFibre A B z, ∀ j k : o.s, j ≠ k →
          ∀ χ, ExactProduct (joint B 0 p) χ → ∀ n m,
            LineEq (localCell B 0 j p) (χ j) (L n) →
            LineEq (localCell B 0 k p) (χ k) (L m) → ∀ i,
            H n i (lower B j u p) =ᵐ[baseFibre A B z] H m i (lower B k u p)) ∧
        ∀ᵐ w ∂baseFibre A B z, ∀ᵐ q ∂A.globalLaw B 1 w, ∀ i n,
          q ∈ W i n ↔ lower B i u q ∈ F n ∧ w ∈ H n i (lower B i u q) := by
  obtain ⟨C,mc,read,matchp⟩ := matched
  let H := fun (n : Index o.s) i (t : ℕ → Bool) => {w | (b w,t) ∈ C i n}
  have hd := earlier_code A B r hc
  have mb := hb.measurable.mono hb.le le_rfl
  refine ⟨H,fun n i => ?_,?_⟩
  · exact ((mb.comp measurable_snd).prodMk measurable_fst) (mc i n)
  filter_upwards [earlier_push A B r hc hb,keep_code hd.le hd.measurable matchp,
    ae_inside hd.le (keep_code hb.le hb.measurable read)] with z hz hm hr
  constructor
  · filter_upwards [hm] with p hp j k ne χ hχ n m hn hm' i
    have hmatch := hp.2
    have eq : c (slots B 0 p r) = c (slots B 0 z r) := hp.1
    rw [eq] at hmatch
    filter_upwards [hz.quasiMeasurePreserving.ae hmatch] with w hw
    exact propext (hw i j k ne χ hχ n m hn hm')
  · filter_upwards [hr] with w hw
    filter_upwards [hw] with q hq i n
    change q ∈ W i n ↔ lower B i u q ∈ F n ∧ (b w,lower B i u q) ∈ C i n
    rw [← hq.1]
    exact hq.2 i n

end Single.Failure
end Dynamics.JointRotation.Join
