import Dynamics.SevenActual
import Dynamics.SevenPartition
import Dynamics.SevenCommonActive
import Dynamics.SevenChoose

/-! # Selecting the earlier base with countably many common profiles -/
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

open Axis
variable [Nonempty (B.val.base.L 0).X] [Nonempty (B.val.base.L 1).X]
  {d : (B.val.base.L 0).X → ℕ → Bool}

def PartitionAt (d : (B.val.base.L 0).X → ℕ → Bool) (z : (B.val.base.L 1).X) : Prop :=
  ∃ (L : Index o.s → (B.val.base.L 0).X → ℂ)
    (F : Index o.s → Set (ℕ → Bool))
    (W : o.s → Index o.s → Set (B.val.base.L 1).X)
    (H : Index o.s → o.s → (ℕ → Bool) → Set (B.val.base.L 1).X),
    FixedBase ((A.bottom B z).map d) (baseFibre A B z) (cells (B.val.base.L 0).μ d)
      (joint B 0) (fun i => lower B i d) (localDraw A B d) (globalKernel A B) L F W H ∧
    Synced ((A.bottom B z).map d) (baseFibre A B z) F H

theorem partition_at (hd : FactorCode (B.val.base.L 0).μ (B.val.base.L 0).H d)
    (pr : ProfiledReturn A B d) :
    ∀ᵐ z ∂(B.val.base.L 1).μ, PartitionAt A B d z := by
  have card : 3 ≤ Fintype.card o.s := by simpa using o.minimal.2.1
  obtain ⟨r⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card o.s)
  obtain ⟨c,b,L,F,E,W,hc,hb,lab,matchings,_⟩ := pr
  obtain ⟨H,base⟩ := actual_base A B r hd hc hb lab (matchings r)
  filter_upwards [base] with z fixed
  haveI := isProbabilityMeasure_map (μ := A.bottom B z) (hd.measurable.mono hd.le le_rfl).aemeasurable
  exact ⟨L,F,W,H,fixed,fixed.synchronize⟩

def Prepared (d : (B.val.base.L 0).X → ℕ → Bool) (z : (B.val.base.L 1).X) : Prop :=
  PartitionAt A B d z ∧ ReturnBase A B d z ∧
  A.bottom B z = cells (B.val.base.L 0).μ d ∘ₘ (A.bottom B z).map d ∧
  ∀ᵐ t ∂(A.bottom B z).map d, ∀ᵐ y ∂cells (B.val.base.L 0).μ d t, d y = t

theorem prepare_base (extn : Nonempty (Map A.raw B.val))
    (gen : A.gen = modelTime U o.R o.i)
    (erg : ∀ i, Ergodic (U i) μ) (inv : ∀ i, Measurable ⇑(U i)⁻¹)
    (pure : Projected μ U ρ moving)
    (sat : Rich A.layout B) (G : (B.val.base.L 1).X → Prop)
    (good : ∀ᵐ z ∂(B.val.base.L 1).μ, G z) :
    ∃ d z, FactorCode (B.val.base.L 0).μ (B.val.base.L 0).H d ∧
      G z ∧ Prepared A B d z := by
  obtain ⟨d,r,hd,hr,hdx⟩ := exists_readable A B extn gen
  have pr := profile_return A B extn gen erg inv pure hd hr hdx sat
  have ready := (partition_at A B hd pr).and (good.and (A.bottom_code B hd))
  obtain ⟨z,⟨part,g,mix,read,_⟩,ret⟩ := select_base A B extn gen erg inv pure hd hr hdx
    (rich_responses A B sat hd) _ ready
  exact ⟨d,z,hd,g,part,ret,mix,read⟩
end Single.Failure
end Dynamics.JointRotation.Join
