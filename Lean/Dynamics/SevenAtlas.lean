import Dynamics.SevenSelect
import Dynamics.SevenCommonEligible

/-! # The actual common sections, their domains, and their return
First choose the earlier base. Only then separate the local domains by
profile. The return is reselected from that refined family. -/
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

theorem prepare_typical (extn : Nonempty (Map A.raw B.val))
    (gen : A.gen = modelTime U o.R o.i)
    (erg : ∀ i, Ergodic (U i) μ) (inv : ∀ i, Measurable ⇑(U i)⁻¹)
    (pure : Projected μ U ρ moving)
    (sat : Rich A.layout B) (G : ((B.val.base.L 0).X → ℕ → Bool) → (B.val.base.L 1).X → Prop)
    (good : ∀ u, FactorCode (B.val.base.L 0).μ (B.val.base.L 0).H u →
      ∀ᵐ z ∂(B.val.base.L 1).μ, G u z) :
    ∃ d z, FactorCode (B.val.base.L 0).μ (B.val.base.L 0).H d ∧
      G d z ∧ Prepared A B d z := by
  obtain ⟨d,r,hd,hr,hdx⟩ := exists_readable A B extn gen
  have pr := profile_return A B extn gen erg inv pure hd hr hdx sat
  have ready := (partition_at A B hd pr).and ((good d hd).and (A.bottom_code B hd))
  obtain ⟨z,⟨part,g,mix,read,_⟩,ret⟩ := select_base A B extn gen erg inv pure hd hr hdx
    (rich_responses A B sat hd) _ ready
  exact ⟨d,z,hd,g,part,ret,mix,read⟩
structure Family (d : (B.val.base.L 0).X → ℕ → Bool) (z : (B.val.base.L 1).X) where
  L : Index o.s → (B.val.base.L 0).X → ℂ
  F : Index o.s → Set (ℕ → Bool)
  W : o.s → Index o.s → Set (B.val.base.L 1).X
  H : Index o.s → o.s → (ℕ → Bool) → Set (B.val.base.L 1).X
  fixed : FixedBase ((A.bottom B z).map d) (baseFibre A B z) (cells (B.val.base.L 0).μ d)
    (joint B 0) (fun i => lower B i d) (localDraw A B d) (globalKernel A B) L F W H
  S : Set (Set (Index o.s × (ℕ → Bool)))
  [ct : Countable S]
  P : S → Set (B.val.base.L 1).X
  part : ProfilePartition ((A.bottom B z).map d) (baseFibre A B z) F H S P

variable {z : (B.val.base.L 1).X}
theorem family_of_prepared (p : Prepared A B d z) : Nonempty (Family A B d z) := by
  obtain ⟨L,F,W,H,h,S,ct,P,part⟩ := p.1
  exact ⟨⟨L,F,W,H,h,S,P,part⟩⟩

namespace Family
variable {A B} (f : Family A B d z)
abbrev J := Option (Index o.s × f.S)
instance countJ : Countable f.J := by
  letI := f.ct
  unfold J
  infer_instance

abbrev profile : f.J → Set (B.val.base.L 1).X := commonDomain (Index o.s) f.P
abbrev sectionFn : f.J → (B.val.base.L 0).X → ℂ :=
  commonSection d f.L (baseFibre A B z) f.F f.H f.S
abbrev region : f.J → Set (ℕ → Bool) :=
  commonLocal (baseFibre A B z) f.F f.H f.S

theorem named (hd : FactorCode (B.val.base.L 0).μ (B.val.base.L 0).H d)
    (p : Prepared A B d z) :
    NamesOver A B d z f.profile (fun _ => f.sectionFn) := by
  letI := f.ct
  have hm := hd.measurable.mono hd.le le_rfl
  haveI := isProbabilityMeasure_map (μ := A.bottom B z) hm.aemeasurable
  exact f.fixed.common_family_of_partition hm p.2.2.2 f.part

theorem simultaneous (p : Prepared A B d z) :
    ∀ᵐ b ∂baseFibre A B z, ∀ᵐ q ∂A.globalLaw B 1 b, ∀ i : o.s, ∀ j : f.J,
      Appears (joint B 0 q) i (cells (B.val.base.L 0).μ d (lower B i d q)) (f.sectionFn j) ↔
        lower B i d q ∈ f.region j ∧ b ∈ f.profile j := by
  letI := f.ct
  exact f.fixed.common_appearance p.2.2.2 f.part

theorem reselect (hd : FactorCode (B.val.base.L 0).μ (B.val.base.L 0).H d)
    (p : Prepared A B d z)
    (T : (B.val.base.L 1).X → Prop) (ht : ∀ᵐ w ∂baseFibre A B z, T w) :
    ReturnAt A B d z f.profile (fun _ => f.sectionFn) T :=
  p.2.1 (f.named hd p) T ht

end Family
end Single.Failure
end Dynamics.JointRotation.Join
