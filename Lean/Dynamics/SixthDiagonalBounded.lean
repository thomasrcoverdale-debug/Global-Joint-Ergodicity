import Dynamics.ThirdCriterion

/-! # Equivalence with pointwise and essentially bounded inputs
The global criterion previously used tests normalized to the unit disk.
Here all complex bounded measurable inputs are admitted, as well as
arbitrary almost everywhere measurable representatives of L∞ classes. -/
open MeasureTheory Filter Topology Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation
open Diagonal Convergence
set_option maxHeartbeats 850000

variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {ρ : ℕ → Times ι → ℝ} {U : ι → Equiv.Perm X}
    {f g : ι → X → ℂ}

def EssentialTest (μ : Measure X) (f : X → ℂ) : Prop :=
  AEMeasurable f μ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂μ, ‖f x‖ ≤ C

omit [IsProbabilityMeasure μ] in
theorem EssentialTest.represent {v : X → ℂ} (h : EssentialTest μ v) :
    ∃ w : X → ℂ, BM w ∧ v =ᵐ[μ] w := by
  obtain ⟨hv,C,hc,hb⟩ := h
  let w := hv.mk v
  let s := {x | ‖w x‖ ≤ C}
  have mw : Measurable w := hv.measurable_mk
  have ms : MeasurableSet s := measurableSet_le mw.norm measurable_const
  refine ⟨s.indicator w,⟨mw.indicator ms,C,hc,fun x => ?_⟩,?_⟩
  · by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx]
      exact hx
    · rw [Set.indicator_of_not_mem hx,norm_zero]
      exact hc
  · filter_upwards [hv.ae_eq_mk,hb] with x he hx
    have e : v x = w x := he
    rw [e] at hx ⊢
    exact (Set.indicator_of_mem (show x ∈ s from hx) w).symm

omit [IsProbabilityMeasure μ] in
theorem BM.essential {v : X → ℂ} (h : BM v) : EssentialTest μ v := by
  obtain ⟨hv,C,hc,hb⟩ := h
  exact ⟨hv.aemeasurable,C,hc,ae_of_all μ hb⟩

omit [IsProbabilityMeasure μ] in
theorem average_congr_all_weights (hu : ∀ i, Pres μ (U i)) (e : ∀ i, f i =ᵐ[μ] g i) :
    ∀ᵐ x ∂μ, ∀ l : Times ι → ℂ, complexAverage l U f x = complexAverage l U g x := by
  have eq (m : Times ι) (i : ι) :
      ∀ᵐ x ∂μ, f i ((U i ^ m i) x) = g i ((U i ^ m i) x) :=
    (hu i (m i)).quasiMeasurePreserving.ae (e i)
  filter_upwards [ae_all_iff.mpr fun m => ae_all_iff.mpr (eq m)] with x hx
  intro l
  exact tsum_congr fun m => congrArg (l m * ·) (prod_congr rfl (fun i _ => hx m i))

def BoundedGlobal (ρ : ℕ → Times ι → ℝ) : Prop :=
  ∀ {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (U : ι → Equiv.Perm X), (∀ i, Ergodic (U i) μ) →
    (∀ i, Measurable ⇑(U i)⁻¹) → (∀ i j, Commute (U i) (U j)) →
    ∀ f : ι → X → ℂ, (∀ i, BM (f i)) →
      Tendsto (fun n => ∫ x, ‖average (ρ n) U f x - ∏ i, ∫ y, f i y ∂μ‖ ^ 2 ∂μ)
        atTop (𝓝 0)

def EssentialGlobal (ρ : ℕ → Times ι → ℝ) : Prop :=
  ∀ {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (U : ι → Equiv.Perm X), (∀ i, Ergodic (U i) μ) →
    (∀ i, Measurable ⇑(U i)⁻¹) → (∀ i j, Commute (U i) (U j)) →
    ∀ f : ι → X → ℂ, (∀ i, EssentialTest μ (f i)) →
      Tendsto (fun n => ∫ x, ‖average (ρ n) U f x - ∏ i, ∫ y, f i y ∂μ‖ ^ 2 ∂μ)
        atTop (𝓝 0)

theorem Global.bounded (h : Global ρ) : BoundedGlobal ρ := by
  intro Y _ ν _ V he hi co F hF
  choose c G _ mG bG eq using fun i => normalize_bm (hF i)
  have t := h ν V he hi co G mG bG
  let C := ∏ i, c i
  have e (n : ℕ) (x : Y) : average (ρ n) V F x = C * average (ρ n) V G x := by
    unfold average
    rw [← tsum_mul_left]
    refine tsum_congr fun m => ?_
    simp only [eq,Pi.smul_apply,smul_eq_mul,prod_mul_distrib,C]
    ring
  have b : (∏ i, ∫ y, F i y ∂ν) = C * ∏ i, ∫ y, G i y ∂ν := by
    simp only [eq,Pi.smul_apply,smul_eq_mul,integral_const_mul,prod_mul_distrib,C]
  simp_rw [e,b,← mul_sub,norm_mul,mul_pow,integral_const_mul]
  simpa using t.const_mul (‖C‖ ^ 2)

theorem BoundedGlobal.essential (h : BoundedGlobal ρ) : EssentialGlobal ρ := by
  intro Y _ ν _ V he hi co F hF
  choose G hG eq using fun i => (hF i).represent
  have b : (∏ i, ∫ y, F i y ∂ν) = ∏ i, ∫ y, G i y ∂ν :=
    prod_congr rfl fun i _ => integral_congr_ae (eq i)
  rw [b]
  apply (h ν V he hi co G hG).congr
  exact fun n => integral_congr_ae
    ((average_congr_all_weights (fun i => Pres.of_ergodic (he i) (hi i)) eq).mono
      fun x hx => congrArg (fun z : ℂ => ‖z - ∏ i, ∫ y, G i y ∂ν‖ ^ 2)
        (hx (fun m => (ρ n m : ℂ))).symm)

theorem EssentialGlobal.disk (h : EssentialGlobal ρ) : Global ρ := by
  intro Y _ ν _ V he hi co F mF bF
  exact h ν V he hi co F (fun i => BM.essential ⟨mF i,1,zero_le_one,bF i⟩)

theorem global_iff_bounded : Global ρ ↔ BoundedGlobal ρ :=
  ⟨Global.bounded,fun h => EssentialGlobal.disk (BoundedGlobal.essential h)⟩

theorem global_iff_essential : Global ρ ↔ EssentialGlobal ρ :=
  ⟨fun h => BoundedGlobal.essential (Global.bounded h),EssentialGlobal.disk⟩

end Dynamics.JointRotation
