import Dynamics.SevenOpAverage
import Dynamics.SevenOpUnitary

/-! # Common projection for transition laws on the counted space
The reversal of a counted edge proves stationarity. Together with
invariance under the transverse kernel at both ends it supplies all
operator hypotheses of the common projection argument. -/
open MeasureTheory ProbabilityTheory Filter ContinuousLinearMap TopologicalSpace
open scoped Classical InnerProductSpace InnerProduct ENNReal
noncomputable section
namespace Dynamics.Joint.Support
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1800

variable {Z B I : Type} [MeasurableSpace Z] [MeasurableSpace B] {ξ : Measure Z} [SigmaFinite ξ]
  {μ : Measure B} [IsProbabilityMeasure μ]
  {T : I → Kernel (B × Z) Z} [∀ i, IsMarkovKernel (T i)] {rev : I → I}

/-- The two counted pair laws needed from label matching. -/
structure Edges (ξ : Measure Z) (μ : Measure B)
    (T : I → Kernel (B × Z) Z) (rev : I → I) : Prop where
  reverse : ∀ᵐ t ∂μ, ∀ i,
    (ξ ⊗ₘ atGlobal (T i) t).map Prod.swap = ξ ⊗ₘ atGlobal (T (rev i)) t
  transverse : ∀ i j, ∀ᵐ s ∂μ, ∀ᵐ t ∂μ,
    both (atGlobal (T j) s) ∘ₘ (ξ ⊗ₘ atGlobal (T i) t) = ξ ⊗ₘ atGlobal (T i) t

abbrev family (ξ : Measure Z) [SigmaFinite ξ] (T : I → Kernel (B × Z) Z)
    [∀ i, IsMarkovKernel (T i)] (i : I) (t : B) := transition ξ (atGlobal (T i) t)

variable (e : Edges ξ μ T rev)
include e

omit [IsProbabilityMeasure μ] in
theorem Edges.stat :
    ∀ᵐ t ∂μ, ∀ i, atGlobal (T i) t ∘ₘ ξ = ξ := by
  filter_upwards [e.reverse] with t ht i
  have h := congrArg (fun r : Measure (Z × Z) => r.map Prod.fst) (ht i)
  change ((ξ ⊗ₘ atGlobal (T i) t).map Prod.swap).map Prod.fst =
    (ξ ⊗ₘ atGlobal (T (rev i)) t).fst at h
  rw [Measure.map_map measurable_fst measurable_swap,Measure.fst_compProd] at h
  exact (Measure.snd_compProd _ _).symm.trans h

omit [IsProbabilityMeasure μ] in
theorem Edges.adj :
    ∀ᵐ t ∂μ, ∀ i, (family ξ T i t)† = family ξ T (rev i) t := by
  filter_upwards [e.reverse,e.stat] with t ht st i
  exact reverse_edge (st i) (st _) (ht i)

omit [IsProbabilityMeasure μ] in
theorem Edges.tests : SquareTests μ (family ξ T) := by
  intro i j x y
  filter_upwards [e.transverse i j,e.stat] with s hs hst
  filter_upwards [hs,e.stat] with t ht htt
  exact square_inner (htt i) (hst j) ht x y

theorem Edges.average (i : I) :
    Mean μ (family ξ T i) (transition ξ (meanKernel μ (T i))) :=
  operator_mean (e.stat.mono fun _ ht => ht i)

local instance : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩

theorem Edges.common [Countable I] [MeasurableSpace.CountablyGenerated Z] (i₀ : I) :
    ∃ (S : Set (Lp ℂ 2 ξ →L[ℂ] Lp ℂ 2 ξ)) (Q : Lp ℂ 2 ξ →L[ℂ] Lp ℂ 2 ξ),
      (∀ᵐ t ∂μ, ∀ i, family ξ T i t ∈ S) ∧ Laws S adjoint ∧
      Q† = Q ∧ Q * Q = Q ∧ (∀ M ∈ S, Shared Q M) ∧
      (∀ v, Q (transition ξ (meanKernel μ (T i₀)) v) =
        transition ξ (meanKernel μ (T i₀)) v) ∧
      (∀ v, transition ξ (meanKernel μ (T i₀)) (Q v) =
        transition ξ (meanKernel μ (T i₀)) v) ∧
      ∀ M ∈ S, ∀ v, M (transition ξ (meanKernel μ (T i₀)) v) =
        transition ξ (meanKernel μ (T i₀)) (M v) := by
  obtain ⟨S,Q,ae,h,symm,idp,sh⟩ := projection i₀ e.tests rev e.adj
  have avg := e.average i₀
  obtain ⟨hf,hg⟩ := avg.sides symm (ae.mono fun _ ht => sh _ (ht i₀))
  refine ⟨S,Q,ae,h,symm,idp,sh,hf,hg,?_⟩
  intro M hm
  exact avg.comm (ae.mono fun _ ht => h.commutes (ht i₀) hm)

end Dynamics.Joint.Support
