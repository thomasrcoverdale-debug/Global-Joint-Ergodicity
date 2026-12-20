import Dynamics.SixthTransportSupport
import Dynamics.AdvanceLabelsCover

/-! # Positive return and finite expansions on the actual sampled layouts -/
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
open Finset
namespace Obstruction
variable {o : Obstruction μ U ρ} [CompactSpace (Metric.closedBall (0:ℂ) o.R)]
  (A : Data μ U ρ (encode U o.hb) o.u o.s)
  (B : Obj A.layout)

variable {w : (B.val.base.L 1).X}

theorem GoodGlobal.sampled_return (hw : GoodGlobal A B w)
    {a : o.s → Model U o.R → ℂ} (ha : ∀ i, BM (a i))
    (hn : tensorValue a (keep o.s (globalPoint A B w)) ≠ 0) :
    Joint.Strip.Positive (fun n => Joint.Strip.mean (twice (ρ n))
      (fun p => ‖∫ y, ∏ i, a i (A.originalZero B (A.translateZero B p i y)) ∂A.bottom B w‖)) := by
  haveI : IsProbabilityMeasure (μ.map (encode U o.hb)) := isProbabilityMeasure_map o.hc.aemeasurable
  have hS : Sides (μ.map (encode U o.hb)) (globalPoint A B w) := hw.occ.marginal
  have hQ : ∀ i, SlotApprox (A.bottom B w) (fun g => g = a i ∘ A.originalZero B)
      (a i ∘ A.originalZero B) := by
    intro i δ hδ
    obtain ⟨m,C,hC,b⟩ := ha i
    exact ⟨_,⟨m.comp hw.read.measurable,C,hC,fun y => b _⟩,rfl,by simp [hδ.le]⟩
  obtain ⟨F,_,eq,hp⟩ := (hw.occ.keep o.s).extension_return
    (fun n => double_prob (q := ρ n) (A.hl n)) o.minimal.1 (hS.keep o.s)
    (fun p => (pointLaw.sides (hu := o.hu) (hc := o.hc) p).keep o.s) ha hn
    hw.read.measurable hw.time hw.layouts _ hQ
  simp_rw [eq] at hp
  exact hp

theorem GoodGlobal.sampled_terms (hw : GoodGlobal A B w)
    {a : o.s → Model U o.R → ℂ} (ha : ∀ i, BM (a i))
    (hn : tensorValue a (keep o.s (globalPoint A B w)) ≠ 0)
    {J : Type} {P : J → Set (B.val.base.L 1).X} {τ : Measure (B.val.base.L 1).X}
    (hb : RobustProfiles τ P w) (ψ : o.s → J → (B.val.base.L 0).X → ℂ)
    (hψ : ∀ i j, BM (ψ i j))
    (hd : ∀ i, SlotApprox (A.bottom B w) (fun F => ∃ s : Finset J,
      (∀ j ∈ s, w ∈ P j) ∧ F = fun y => ∑ j ∈ s, ψ i j y) (a i ∘ A.originalZero B)) :
    ∃ (E : Finset J) (v : o.s → J), (∀ j ∈ E, w ∈ P j) ∧ 0 < τ {y | ∀ j ∈ E, y ∈ P j} ∧
      (∀ i, v i ∈ E) ∧ Joint.Strip.Positive (fun n => Joint.Strip.mean (twice (ρ n))
        (fun p => ‖∫ y, ∏ i, ψ i (v i) (A.translateZero B p i y) ∂A.bottom B w‖)) := by
  haveI : IsProbabilityMeasure (μ.map (encode U o.hb)) := isProbabilityMeasure_map o.hc.aemeasurable
  have hS : Sides (μ.map (encode U o.hb)) (globalPoint A B w) := hw.occ.marginal
  exact (hw.occ.keep o.s).common_terms (fun n => double_prob (q := ρ n) (A.hl n))
    o.minimal.1 (hS.keep o.s) (fun p => (pointLaw.sides (hu := o.hu) (hc := o.hc) p).keep o.s)
    ha hn hw.read.measurable hw.time hw.layouts hb ψ hψ hd

variable {f : Slots ι → Model U o.R → ℂ}
theorem Marked.sampled_return (extn : Nonempty (Map A.raw B.val)) (h : o.Marked o.index f)
    {Good : (B.val.base.L 1).X → Prop} (hg : ∀ᵐ w ∂(B.val.base.L 1).μ, Good w)
    {J : Type} [Countable J] (P : J → Set (B.val.base.L 1).X) :
    ∃ w, Good w ∧ GoodGlobal A B w ∧
      tensorValue (fun j : o.s => f j.val) (keep o.s (globalPoint A B w)) ≠ 0 ∧
      RobustProfiles (B.val.base.L 1).μ P w ∧
      Joint.Strip.Positive (fun n => Joint.Strip.mean (twice (ρ n))
        (fun p => ‖∫ y, ∏ i : o.s, f i.val (A.originalZero B (A.translateZero B p i y)) ∂A.bottom B w‖)) := by
  obtain ⟨w,gw,hw,nz,hb⟩ := h.select_global A B extn hg P
  refine ⟨w,gw,hw,nz,hb,hw.sampled_return A B ?_ nz⟩
  exact fun i => ⟨h.measurable _,1,zero_le_one,h.bounded _⟩

end Obstruction
end Dynamics.JointRotation.Join
