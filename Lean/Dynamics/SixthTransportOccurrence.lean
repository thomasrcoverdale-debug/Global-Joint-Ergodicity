import Dynamics.SixthTransportAtBase
import Dynamics.SixthTransportPrune
import Dynamics.SixthSignalEnd

/-! # From binary and matched occurrences to a positive projected tuple -/
open MeasureTheory ProbabilityTheory Filter
open scoped Classical InnerProductSpace
noncomputable section
namespace Dynamics.JointRotation.Join.Profiles
open Plane.Shared
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 1536
variable {I N U B Q J Y : Type} [MeasurableSpace U] [MeasurableSpace B]
  [MeasurableSpace Q] [MeasurableSpace Y] {ν : Measure U}
  {ρ : Measure B}
  {κ : Kernel U Y} {u : Y → U}
  {φ : I → Option N → Y → ℂ} {D : N → Set U}

variable [Fintype I]

def OccurrenceData (ν : Measure U) (ρ : Measure B) (κ : Kernel U Y)
    (ξ : Q → Measure (I → Y)) (e : I → Q → U) (π : B → Measure Q) : Prop :=
  ∃ (N : Type) (_ : Countable N) (D : N → Set U) (φ : I → Option N → Y → ℂ)
    (K : I → Kernel U Q) (other : I → Q → U) (E : N → I → U → Set B)
    (event : I → N → U → Set Q),
    OrthList ν κ D φ ∧
    (∀ i, Measurable (other i)) ∧
    (∀ i, ∀ᵐ t ∂ν, (K i t).map (other i) = ν) ∧
    (∀ n i, MeasurableSet {z : U × B | z.2 ∈ E n i z.1}) ∧
    (∀ n, MeasurableSet (D n)) ∧
    (∀ᵐ t ∂ν, ∀ n, t ∈ D n → ∃ i, 0 < K i t (event i n t)) ∧
    (∀ i, ∀ᵐ t ∂ν, ∀ᵐ q ∂K i t, ∀ n, t ∈ D n → q ∈ event i n t →
      ∃ k, ∀ j, E k j (other i q) =ᵐ[ρ] E n j t) ∧
    (∀ᵐ b ∂ρ, ∀ i, ∀ᵐ q ∂π b, ∀ v ∈ slotExact (ξ q) (κ (e i q)) i,
      (∃ c : ℂ, ⇑v =ᵐ[κ (e i q)] fun _ => c) ∨
      ∃ n, e i q ∈ D n ∧ b ∈ E n i (e i q) ∧ ∃ c : ℂ,
        ⇑v =ᵐ[κ (e i q)] fun y => c * φ i (some n) y)

end Dynamics.JointRotation.Join.Profiles
end
open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join
open Plane.Shared Saturation Saturation.Inverse Saturation.Inverse.Ordered Ordered Ordered.Regression
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1536
attribute [local instance high] Ordered.labelMeas Ordered.labelBorel Ordered.labelCompact Ordered.labelMetric
variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}
open Profiles
namespace Obstruction
variable {o : Obstruction μ U ρ} [CompactSpace (Metric.closedBall (0:ℂ) o.R)]
  (A : Data μ U ρ (encode U o.hb) o.u o.s)
  (B : Obj A.layout)
variable [Nonempty (B.val.base.L 0).X]
  {d : (B.val.base.L 0).X → ℕ → Bool}
  {f : Slots ι → Model U o.R → ℂ}

def OccursOver (d : (B.val.base.L 0).X → ℕ → Bool) (z : (B.val.base.L 1).X) :=
  OccurrenceData ((A.bottom B z).map d) (baseFibre A B z) (cells (B.val.base.L 0).μ d)
    (joint B 0) (fun i => d ∘ (fun v => slots B 0 v i)) (A.globalLaw B 1)

theorem names_over_of_occurrence (hd : FactorCode (B.val.base.L 0).μ (B.val.base.L 0).H d)
    (occ : ∀ᵐ z ∂(B.val.base.L 1).μ, OccursOver A B d z) :
    ∀ᵐ z ∂(B.val.base.L 1).μ, ∃ (J : Type) (_ : Countable J)
      (P : J → Set (B.val.base.L 1).X) (χ : o.s → J → (B.val.base.L 0).X → ℂ),
      NamesOver A B d z P χ := by
  have h := A.bottom_code B hd
  have hm : Measurable d := hd.measurable.mono hd.le le_rfl
  filter_upwards [occ,h,base_bottom A B,ae_inside (Field.sub B.val (A.layout.earlier 0)) h]
    with z hz reg eq inside
  haveI := isProbabilityMeasure_map (μ := A.bottom B z) hm.aemeasurable
  have side : ∀ᵐ w ∂baseFibre A B z, ∀ i : o.s, MeasurePreserving (d ∘ (fun v => slots B 0 v i))
      (A.globalLaw B 1 w) ((A.bottom B z).map d) := by
    filter_upwards [eq,inside] with w e he
    rw [← e]
    exact he.2.2
  obtain ⟨N,hN,D,φ,K,other,E,event,orth,mo,pair,me,md,pos,matching,listed⟩ := hz
  exact named_selection hm reg.2.1 side orth K other mo pair me md event pos matching listed

theorem Marked.return_of_occurrence (extn : Nonempty (Map A.raw B.val))
    (h : o.Marked o.index f) (sat : Rich A.layout B)
    (gen : A.gen = modelTime U o.R o.index)
    (sp : ∀ i : o.s, ∀ᵐ x ∂(B.val.base.L 2).μ, A.axis.BlockSpans B i i x)
    (occ : ∀ d, FactorCode (B.val.base.L 0).μ (B.val.base.L 0).H d →
      ∀ᵐ z ∂(B.val.base.L 1).μ, OccursOver A B d z) :
    ∃ d, FactorCode (B.val.base.L 0).μ (B.val.base.L 0).H d ∧ SelectedReturn A B d := by
  obtain ⟨d,r,hd,hr,hdx⟩ := exists_readable A B extn gen
  exact ⟨d,hd,h.projected_at_base A B extn hd hr hdx (fibre_responses A B sat hd sp)
    (names_over_of_occurrence A B hd (occ d hd))⟩

end Obstruction
end Dynamics.JointRotation.Join
