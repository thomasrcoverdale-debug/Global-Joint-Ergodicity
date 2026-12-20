import Dynamics.EightWeakStrong

/-! # Checking actual weak convergence in complex L²

The scalar tests imply convergence against every L² vector. In the joint
example a single bounded measurable input gives a sequence of vectors
with no weak limit at all. -/
open MeasureTheory Filter Topology Finset
open scoped Classical InnerProductSpace ComplexConjugate
noncomputable section
namespace Dynamics.ThreeDot
open Dynamics.JointRotation Dynamics.JointRotation.Convergence
set_option maxHeartbeats 1000000
variable {X : Type} [MeasurableSpace X] {μ : Measure X} {U V : Equiv.Perm X}

theorem inner_average (g : Lp ℂ 2 μ) (f : ℕ → Lp ℂ 2 μ) (N : ℕ) :
    ⟪g,average f N⟫_ℂ = logAvg (fun k => ⟪g,f k⟫_ℂ) N := by
  rw [average,logSum,← algebraMap_smul ℂ _ _,inner_smul_right,inner_sum]
  simp only [logAvg,map_inv₀,map_natCast]

theorem inner_element (g : Lp ℂ 2 μ) {f : X → ℂ} (h : MemLp f 2 μ) :
    ⟪g,element μ f⟫_ℂ = ∫ x, f x * conj (g x) ∂μ := by
  rw [L2.inner_def,element,dif_pos h]
  refine integral_congr_ae ?_
  filter_upwards [h.coeFn_toLp] with x hx
  rw [hx,RCLike.inner_apply]

def WeakL2 (μ : Measure X) (U : Equiv.Perm X) : Prop :=
  ∀ f g : Lp ℂ 2 μ, Tendsto (fun N =>
    ⟪g,average (fun k => element μ (fun x => f ((U^k) x))) N⟫_ℂ) atTop
    (𝓝 ⟪g,element μ (fun _ => ∫ x, f x ∂μ)⟫_ℂ)

theorem WeakErgodic.to_L2 [IsProbabilityMeasure μ] (weak : WeakErgodic μ U)
    (pres : MeasurePreserving U μ μ) : WeakL2 μ U := by
  intro f g
  have cg : MemLp (fun x => conj (g x)) 2 μ :=
    (Lp.memLp g).mono (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.memLp g).1)
      (ae_of_all _ fun x => (Complex.norm_conj _).le)
  have eq (k : ℕ) : MemLp (fun x => f ((U^k) x)) 2 μ :=
    (Lp.memLp f).comp_measurePreserving (by rw [Equiv.Perm.coe_pow]; exact pres.iterate k)
  simp_rw [inner_average,inner_element g (eq _),
    inner_element g (memLp_const (∫ x, f x ∂μ)),integral_const_mul]
  exact weak f _ (Lp.memLp f) cg

def pairOrbit (μ : Measure X) (U V : Equiv.Perm X) (f : X → ℂ) (k : ℕ) : Lp ℂ 2 μ :=
  element μ (fun x => f ((U^k) x) * f ((V^k) x))

variable [IsProbabilityMeasure μ] {h : X → ℂ}

theorem Example.inner_pair (a : Example μ U V h) (k : ℕ) :
    ⟪element μ h,pairOrbit μ U V h k⟫_ℂ =
      (∫ x, h x * h ((U^k) x) * h ((V^k) x) ∂μ) := by
  have b : BM h := ⟨a.meas,1,zero_le_one,fun x => (a.unit x).le⟩
  have bm : MemLp (fun x => h ((U^k) x) * h ((V^k) x)) 2 μ := by
    rw [Equiv.Perm.coe_pow,Equiv.Perm.coe_pow]
    apply MemLp.of_bound ((a.meas.comp (a.presU.measurable.iterate k)).mul
      (a.meas.comp (a.presV.measurable.iterate k))).aestronglyMeasurable 1
    filter_upwards with x
    simp [norm_mul,a.unit]
  rw [pairOrbit,inner_element _ bm]
  apply integral_congr_ae
  filter_upwards [element_ae (μ := μ) b] with x hx
  rw [hx,show conj (h x) = h x from a.real x,mul_comm _ (h x),mul_assoc]

theorem Example.no_weak_limit (a : Example μ U V h) :
    ¬ ∃ w : Lp ℂ 2 μ, ∀ g : Lp ℂ 2 μ,
      Tendsto (fun N => ⟪g,average (pairOrbit μ U V h) N⟫_ℂ) atTop (𝓝 ⟪g,w⟫_ℂ) := by
  rintro ⟨w,hw⟩
  have lim := hw (element μ h)
  simp_rw [inner_average,a.inner_pair] at lim
  exact oscillates a.triple _ lim

theorem Example.weak_L2_failure (a : Example μ U V h) :
    WeakL2 μ (U * V⁻¹) ∧ WeakL2 μ (V * U⁻¹) ∧
    WeakL2 (μ.prod μ) (U.prodCongr V) ∧
    ¬ ∃ w : Lp ℂ 2 μ, ∀ g : Lp ℂ 2 μ,
      Tendsto (fun N => ⟪g,average (pairOrbit μ U V h) N⟫_ℂ) atTop (𝓝 ⟪g,w⟫_ℂ) := by
  let u : X ≃ᵐ X := ⟨U,a.presU.measurable,a.invU⟩
  let v : X ≃ᵐ X := ⟨V,a.presV.measurable,a.invV⟩
  exact ⟨a.mixD.weak.to_L2 (a.presU.comp (MeasurePreserving.symm v a.presV)),
    a.mixD'.weak.to_L2 (a.presV.comp (MeasurePreserving.symm u a.presU)),
    a.mixProd.weak.to_L2 (a.presU.prod a.presV),a.no_weak_limit⟩

end Dynamics.ThreeDot
