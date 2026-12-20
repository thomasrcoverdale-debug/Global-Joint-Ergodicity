import Dynamics.SixthLatticeGlobal
import Dynamics.SixthTransportProfiles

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

namespace Single
open Joint.Strip

omit [Fintype ι] in
theorem positive_fst (hl : ∀ n, Law (ρ n)) {f : PairTimes ι → ℝ}
    (cong : ∀ p, f p = f (p.1,p.1))
    (h : Positive (fun n => mean (twice (ρ n)) f)) :
    Positive (fun n => mean (ρ n) fun t => f (t,t)) := by
  obtain ⟨δ,hδ,fr⟩ := h
  refine ⟨δ,hδ,fr.mono fun n hn => ?_⟩
  unfold mean at *
  dsimp only at hn ⊢
  have sum : Summable (fun p => twice (ρ n) p * f p) := by
    apply Classical.byContradiction
    intro no
    rw [tsum_eq_zero_of_not_summable no] at hn
    exact not_le_of_gt hδ hn
  rw [sum.tsum_prod] at hn
  apply hn.trans_eq
  apply tsum_congr
  intro t
  have e : (fun a => twice (ρ n) (t,a) * f (t,a)) =
      fun a => twice (ρ n) (t,a) * f (t,t) := funext fun a => congrArg _ (cong (t,a))
  rw [e]
  simp [twice,tsum_mul_right,tsum_mul_left,(hl n).2.tsum_eq]

namespace Failure
variable {moving : Set ι} {o : Failure μ U ρ moving} [CompactSpace (Metric.closedBall (0:ℂ) o.R)]
  (A : Data μ U ρ (encode U o.hb) o.u o.s)
  (B : Obj A.layout)

theorem translate_fst (p : PairTimes ι) (j : o.s) :
    A.translateZero B p j = A.translateZero B (p.1,p.1) j := by
  obtain ⟨i,hi⟩ := mem_first (o.sub j.property)
  have he : move U p j.val = move U (p.1,p.1) j.val := by rw [hi]; rfl
  unfold Data.translateZero
  rw [he]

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


def baseFibre (w : (B.val.base.L 1).X) :=
  condExpKernel (B.val.base.L 1).μ ((A.layout.earlier 0).read B.val) w

theorem conditional_single (extn : Nonempty (Map A.raw B.val))
    {f : Slots ι → Model U o.R → ℂ} (hf : ∀ i, BM (f i))
    (hn : (∫ y, ∏ j ∈ o.s, f j (y j) ∂o.ν) ≠ 0)
    {Good : (B.val.base.L 1).X → Prop} (hg : ∀ᵐ w ∂(B.val.base.L 1).μ, Good w)
    {J : Type} [Countable J] (P : J → Set (B.val.base.L 1).X) (hP : ∀ j, MeasurableSet (P j)) :
    ∃ w, Good w ∧ GoodGlobal A B w ∧
      tensorValue (fun j : o.s => f j.val) (keep o.s (globalPoint A B w)) ≠ 0 ∧
      RobustProfiles (baseFibre A B w) P w ∧
      Joint.Strip.Positive (fun n => Joint.Strip.mean (ρ n)
        (fun p => ‖∫ y, ∏ i : o.s, f i.val (A.originalZero B (A.translateZero B (p,p) i y)) ∂A.bottom B w‖)) := by
  have hp := ae_conditional_profiles (B.val.base.L 1).μ
    (Field.sub B.val (A.layout.earlier 0)) P hP
  obtain ⟨w,⟨gw,hb⟩,hw,nz,_⟩ := select_global A B extn hf hn (hg.and hp) P
  have pos := hw.sampled_return A B (fun j => hf j.val) nz
  refine ⟨w,gw,hw,nz,hb,positive_fst A.hl ?_ pos⟩
  intro p
  simp_rw [fun j => translate_fst A B p j]

end Failure
end Single
end Dynamics.JointRotation.Join
