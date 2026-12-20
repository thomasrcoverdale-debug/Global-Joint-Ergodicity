import Dynamics.SevenBase
import Dynamics.SevenProfile
import Dynamics.SevenLiftGlobal
import Dynamics.SevenPairBase

/-! # The concrete base law of a single graph obstruction -/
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

variable [Nonempty (B.val.base.L 0).X] [Nonempty (B.val.base.L 1).X]
  {E : Index o.s → Set (B.val.base.L 1).X}

abbrev globalKernel :=
  (condExpKernel (B.val.base.L 1).μ (B.val.label 1)).comap id (measurable_id'' (B.val.sub 1))

abbrev localDraw (u : (B.val.base.L 0).X → ℕ → Bool) (i : o.s) :=
  cells (B.val.base.L 1).μ (lower B i u)

theorem dictionary_positive
    (hu : FactorCode (B.val.base.L 0).μ (B.val.base.L 0).H u)
    (lab : labels B u L F E W) :
    ∀ᵐ z ∂(B.val.base.L 1).μ, ∀ᵐ t ∂(A.bottom B z).map u,
      ∀ n, t ∈ F n → ∃ i, 0 < localDraw A B u i t (W i n) := by
  apply transfer_bottom A B hu
  refine ae_all_iff.mpr fun n => ?_
  have hi := B.val.base.preserve (A.layout.last 0 n.1)
  have mu := hu.measurable.mono hu.le le_rfl
  have hp : MeasurePreserving (lower B n.1 u) (B.val.base.L 1).μ ((B.val.base.L 0).μ.map u) :=
    (show MeasurePreserving u (B.val.base.L 0).μ ((B.val.base.L 0).μ.map u) from
      ⟨mu,rfl⟩).comp hi
  have point := cells.read (η := (B.val.base.L 1).μ) hp.measurable
  have mix := cells.mixture (η := (B.val.base.L 1).μ) hp.measurable
  rw [hp.map_eq] at point mix
  filter_upwards [point,lab.1.occ n,fibre_transfer mix lab.2.2] with t ht ho hw dn
  refine ⟨n.1,lt_of_lt_of_le (lab.1.positive n t dn) (measure_mono_ae ?_)⟩
  filter_upwards [ht,ho,hw] with q hq hq' eq hit
  apply (eq n.1 n).mpr
  rw [hq]
  exact ⟨dn,hq' hit⟩

theorem actual_base (r : o.s)
    (hu : FactorCode (B.val.base.L 0).μ (B.val.base.L 0).H u)
    (hc : FactorCode (B.val.base.L 0).μ (B.val.label 0) c)
    (hb : FactorCode (B.val.base.L 1).μ (B.val.label 1) b)
    (lab : labels B u L F E W) (matched : Matched B r u c b L F W) :
    ∃ H : Index o.s → o.s → (ℕ → Bool) → Set (B.val.base.L 1).X,
      ∀ᵐ z ∂(B.val.base.L 1).μ,
      FixedBase ((A.bottom B z).map u) (baseFibre A B z) (cells (B.val.base.L 0).μ u)
        (joint B 0) (fun i => lower B i u) (localDraw A B u) (globalKernel A B) L F W H := by
  obtain ⟨H,mH,fib⟩ := fibre_profiles A B r hc hb matched
  have card : 3 ≤ Fintype.card o.s := by simpa using o.minimal.2.1
  have full := joint_all B 0 (le_trans (by decide : 2 ≤ 3) card)
  have marg (i : o.s) : ∀ᵐ p ∂(B.val.base.L 1).μ, localCell B 0 i p =
      cells (B.val.base.L 0).μ u (lower B i u p) :=
    ((B.val.base.preserve (A.layout.last 0 i)).quasiMeasurePreserving.ae hu.cells_eq).mono
      fun _ h => h.symm
  have ml (i : o.s) := (hu.measurable.mono hu.le le_rfl).comp
    (B.val.base.preserve (A.layout.last 0 i)).measurable
  have pt (i : o.s) : ∀ᵐ z ∂(B.val.base.L 1).μ, ∀ᵐ t ∂(A.bottom B z).map u,
      ∀ᵐ p ∂localDraw A B u i t, lower B i u p = t := by
    apply transfer_bottom A B hu
    have hp := B.val.base.preserve (A.layout.last 0 i)
    have point := cells.read (η := (B.val.base.L 1).μ) (ml i)
    rw [← Measure.map_map (hu.measurable.mono hu.le le_rfl) hp.measurable,hp.map_eq] at point
    exact point
  have t := ae_inside (Field.sub B.val (A.layout.earlier 0))
    (full.and ((ae_all_iff.mpr marg).and (lab.1.cover.and lab.2.2)))
  refine ⟨H,?_⟩
  filter_upwards [fib,t,ae_all_iff.mpr pt,fixed_orth A B hu lab,slot_mixture A B hu,
    pair_marginal A B hu,global_mixture A B,global_side A B hu,dictionary_positive A B hu lab]
    with z hf ht hpt ort mix pair glob side pos
  refine ⟨card,ml,lab.1.domain,lab.2.1,mH,ort,lab.1.unit,mix,hpt,pair,glob,side,pos,?_,
    ht.mono (fun _ h => h.2.2.1),ht.mono (fun _ h => h.2.2.2),hf.2,?_⟩
  · filter_upwards [ht] with q hq
    have eq := hq.2.1
    refine ⟨fun i => ?_,fun s hs => ?_⟩
    · rw [← eq i]
      exact hq.1.1 i
    · simp_rw [← eq]
      exact hq.1.2 s hs
  · filter_upwards [ht,hf.1] with q hq hm i j ne χ ex n m ln lm
    apply hm i j ne χ ex n m
    · rwa [hq.2.1 i]
    · rwa [hq.2.1 j]

end Single.Failure
end Dynamics.JointRotation.Join
