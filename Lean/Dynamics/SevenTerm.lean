import Dynamics.SevenAtlas
import Dynamics.SevenCommonPick

/-! # A fixed common event and one projected term on the original law -/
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

variable {z : (B.val.base.L 1).X}
namespace Family
variable {A B} (f : Family A B d z)

structure Term where
  w : (B.val.base.L 1).X
  a : o.s → Model U o.R → ℂ
  v : o.s → f.J
  E : Set (B.val.base.L 1).X
  measurable : MeasurableSet E
  mass : 0 < baseFibre A B z E
  chosen : w ∈ E
  incl : ∀ i, E ≤ᵐ[baseFibre A B z] f.profile (v i)
  good : GoodGlobal A B w
  eq : A.bottom B w = A.bottom B z
  test : ∀ i, BM (a i)
  lines : ∀ i, BM (f.sectionFn (v i))
  nz : tensorValue a (keep o.s (globalPoint A B w)) ≠ 0
  center : ∀ i : o.s, i.val = Sum.inl o.i →
    (μ.map (encode U o.hb))[a i|centerField o] =ᵐ[μ.map (encode U o.hb)] 0
  sq : ∀ i : o.s, i.val = Sum.inl o.i →
    ∀ᵐ t ∂(A.bottom B z).map d, let κ := cells (B.val.base.L 0).μ d t
    ∀ᵐ q ∂κ.prod κ, Tendsto (fun N : ℕ => Dynamics.Joint.Strip.square
      (fun n y => a i (A.originalZero B (A.timeZero B n y))) N q) atTop (𝓝 0)
  pos : Joint.Strip.Positive (fun n => Joint.Strip.mean (ρ n)
    (fun p => ‖∫ y, ∏ i, lineProjection (cells (B.val.base.L 0).μ d) d (f.sectionFn (v i))
      (a i ∘ A.originalZero B) (A.translateZero B (p,p) i y) ∂A.bottom B w‖))

theorem term (hd : FactorCode (B.val.base.L 0).μ (B.val.base.L 0).H d)
    (p : Prepared A B d z)
    (T : (B.val.base.L 1).X → Prop) (ht : ∀ᵐ w ∂baseFibre A B z, T w) :
    ∃ l : f.Term, T l.w := by
  obtain ⟨w,tw,hw,eq,_,a,ba,nz,center,sq,F,v,mem,pos,ve,ret⟩ := f.reselect hd p T ht
  have hn := f.named hd p
  let E := {l | ∀ j ∈ F, l ∈ f.profile j}
  have me : MeasurableSet E := by
    simp only [E,Set.setOf_forall]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => hn.profiles j
  have inc (i : o.s) : E ≤ᵐ[baseFibre A B z] f.profile (v i) :=
    ae_of_all _ fun _ h => h _ (ve i)
  exact ⟨⟨w,a,v,E,me,pos,mem,inc,hw,eq,ba,fun i => hn.bm i (v i),nz,center,sq,ret⟩,tw⟩

variable {f}
theorem Term.on_event (l : f.Term) :
    ∀ᵐ b ∂baseFibre A B z, b ∈ l.E → ∀ᵐ q ∂A.globalLaw B 1 b,
      ∀ i : o.s, ∀ n, eligible (baseFibre A B z) f.F f.H l.E (lower B i d q) n →
        Appears (joint B 0 q) i (cells (B.val.base.L 0).μ d (lower B i d q)) (symbol f.L n) := by
  letI := f.ct
  exact f.fixed.eligible_appearance f.part l.E

end Family
end Single.Failure
end Dynamics.JointRotation.Join
