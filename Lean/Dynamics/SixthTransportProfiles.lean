import Dynamics.SixthTransportReturn
/-! # Robust common profiles relative to a fixed base label -/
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

theorem ae_conditional_profiles {Ω J : Type} {H : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    [StandardBorelSpace Ω] [Countable J] (σ : Measure Ω) [IsProbabilityMeasure σ]
    (hh : H ≤ m) (P : J → Set Ω) (hP : ∀ j, MeasurableSet (P j)) :
    ∀ᵐ b ∂σ, RobustProfiles (condExpKernel σ H b) P b := by
  unfold RobustProfiles
  apply ae_all_iff.mpr
  intro s
  let E := {y | ∀ i ∈ s, y ∈ P i}
  have mE : MeasurableSet E := by
    simp only [E,Set.setOf_forall]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => hP j
  let p := fun t : Ω × Ω => t.2 ∈ E → 0 < condExpKernel σ H t.1 E
  have mp : MeasurableSet[H.prod m] {t | p t} := by
    have h₁ := @measurable_snd Ω Ω H m _ mE
    have h₂ := ((condExpKernel σ H).measurable_coe mE).comp (@measurable_fst Ω Ω H m)
    have e : {t | p t} = {t : Ω × Ω | t.2 ∈ E}ᶜ ∪
        {t : Ω × Ω | 0 < condExpKernel σ H t.1 E} := by
      ext t
      simp [p,imp_iff_not_or]
    rw [e]
    exact h₁.compl.union (measurableSet_lt measurable_const h₂)
  have hp : ∀ᵐ t ∂(σ.trim hh) ⊗ₘ condExpKernel σ H, p t := by
    refine Measure.ae_compProd_of_ae_ae mp (ae_of_all _ fun x => ?_)
    exact (ae_robust_profiles _ P).mono fun _ h => h s
  rw [compProd_trim_condExpKernel hh] at hp
  have h : @Measurable Ω (Ω × Ω) m (H.prod m) (fun x => (id x,id x)) :=
      (measurable_id'' hh).prodMk measurable_id
  exact (ae_map_iff (mβ := H.prod m) (p := p) (μ := σ)
    (f := fun x => (id x,id x)) ⟨_,h,EventuallyEq.rfl⟩ mp).mp hp

namespace Obstruction
variable {o : Obstruction μ U ρ} [CompactSpace (Metric.closedBall (0:ℂ) o.R)]
  (A : Data μ U ρ (encode U o.hb) o.u o.s)
  (B : Obj A.layout)

def baseFibre (w : (B.val.base.L 1).X) :=
  condExpKernel (B.val.base.L 1).μ ((A.layout.earlier 0).read B.val) w

theorem Marked.conditional_return (extn : Nonempty (Map A.raw B.val))
    {f : Slots ι → Model U o.R → ℂ} (h : o.Marked o.index f)
    {Good : (B.val.base.L 1).X → Prop} (hg : ∀ᵐ w ∂(B.val.base.L 1).μ, Good w)
    {J : Type} [Countable J] (P : J → Set (B.val.base.L 1).X) (hP : ∀ j, MeasurableSet (P j)) :
    ∃ w, Good w ∧ GoodGlobal A B w ∧
      tensorValue (fun j : o.s => f j.val) (keep o.s (globalPoint A B w)) ≠ 0 ∧
      RobustProfiles (baseFibre A B w) P w ∧
      Joint.Strip.Positive (fun n => Joint.Strip.mean (twice (ρ n))
        (fun p => ‖∫ y, ∏ i : o.s, f i.val (A.originalZero B (A.translateZero B p i y)) ∂A.bottom B w‖)) := by
  have hp := ae_conditional_profiles (B.val.base.L 1).μ
    (Field.sub B.val (A.layout.earlier 0)) P hP
  obtain ⟨w,⟨gw,hb⟩,hw,nz,_,pos⟩ := h.sampled_return A B extn (hg.and hp) P
  exact ⟨w,gw,hw,nz,hb,pos⟩

end Obstruction
end Dynamics.JointRotation.Join
