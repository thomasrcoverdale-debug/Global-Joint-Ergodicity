import Dynamics.EightFamiliesErgodic
import Dynamics.ThirdCenter

/-! # Individual pure point projections without ergodicity

Use one generator. Compressing an L² eigenvector into the closed unit
disk preserves its eigenvalue even if its modulus varies across components.
Thus the projection on the individual eigenfunction field lies in the L²
closure of finite sums of bounded eigenfunctions. Its residual pairs to
zero with every L² eigenvector. Frequencies here are constant globally.
-/
open MeasureTheory Filter
open scoped Classical ComplexConjugate InnerProductSpace
noncomputable section
namespace Dynamics.JointRotation.Sequences
open Diagonal Diagonal.Coding
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 1600
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {T : Equiv.Perm X} {g : X → ℂ}

omit [IsProbabilityMeasure μ] in
private theorem individual_code (ht : Pres μ T) :
    individualField μ T ≤ supported (obs μ T) := by
  refine iSup_le fun _ => iSup_le fun z => iSup_le fun v => iSup_le fun hv => ?_
  let f (x : X) := compress (v x)
  have m : Measurable f := compress_meas.comp (Lp.stronglyMeasurable v).measurable
  have mf : Measurable fun x => (f x : ℂ) := measurable_subtype_coe.comp m
  have eq : ∀ᵐ x ∂μ, (f (T x) : ℂ) = (z:ℂ) * (f x : ℂ) := by
    filter_upwards [hv] with x hx
    change v (T x) = _ at hx
    simp only [f,hx,compress_mul]
  have b (x : X) : ‖(f x : ℂ)‖ ≤ 1 := by
    simpa only [dist_zero_right] using Metric.mem_closedBall.mp (f x).property
  let a : Atom μ T := ⟨f,⟨mf,1,zero_le_one,b⟩,z,eigen_iterate (g := fun x => (f x : ℂ)) (z := z) ht eq⟩
  have mc : Measurable[supported (obs μ T)] f := coord (obs μ T) a
  have mv : Measurable[supported (obs μ T)] (⇑v) := by
    rw [show ⇑v = recover ∘ f from funext fun x => (recover_compress (v x)).symm]
    exact recover_meas.comp mc
  exact mv.comap_le

theorem individual_poly (ht : Pres μ T) (mg : Measurable[individualField μ T] g)
    (hg : MemLp g 2 μ) (ε : ℝ) (hε : 0 < ε) :
    ∃ w, Poly μ T w ∧ (∫ x, ‖g x - w x‖ ^ 2 ∂μ) < ε := by
  obtain ⟨s,hs,H,mH,e⟩ := factors _ (mg.mono (individual_code ht) le_rfl)
  letI : Countable s := hs.to_subtype
  letI : CompactSpace Disk := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let p := code (obs μ T) s
  have mp : Measurable p := measurable_pi_lambda _ fun j => obs_meas j.val
  haveI : IsProbabilityMeasure (μ.map p) := isProbabilityMeasure_map mp.aemeasurable
  rw [e] at hg ⊢
  exact pull_dense mp (Coding.separates s) mH hg ε hε

theorem individual_condExp_poly (ht : Pres μ T) (hg : MemLp g 2 μ) (ε : ℝ) (hε : 0 < ε) :
    ∃ w, Poly μ T w ∧ (∫ x, ‖(μ[g|individualField μ T]) x - w x‖ ^ 2 ∂μ) < ε := by
  refine individual_poly ht stronglyMeasurable_condExp.measurable ?_ ε hε
  exact (memLp_congr_ae (hg.condExpL2_ae_eq_condExp (𝕜 := ℂ)
    (eigenField_le μ (fun _ : Unit => T)))).mp (Lp.memLp _)

/-- The two characterizing properties of the orthogonal projection. -/
theorem individual_projection (ht : Pres μ T) (hg : MemLp g 2 μ) :
    (∀ ε : ℝ, 0 < ε → ∃ w, Poly μ T w ∧
      (∫ x, ‖(μ[g|individualField μ T]) x - w x‖ ^ 2 ∂μ) < ε) ∧
      OffKronecker μ T (fun x => g x - (μ[g|individualField μ T]) x) := by
  refine ⟨individual_condExp_poly ht hg,?_⟩
  intro z v h
  let U := fun _ : Unit => T
  let F := hg.toLp g
  let P : Lp ℂ 2 μ := condExpL2 ℂ ℂ (eigenField_le μ U) F
  have hp : ⇑P =ᵐ[μ] μ[g|individualField μ T] :=
    hg.condExpL2_ae_eq_condExp (𝕜 := ℂ) (eigenField_le μ U)
  have e : ⟪F-P,v⟫_ℂ = 0 := by
    rw [inner_sub_left]
    exact sub_eq_zero.mpr (inner_condExpL2_eq_inner_fun (𝕜 := ℂ) (eigenField_le μ U) F v
      (eigen_meas (U := U) () z v h)).symm
  rw [L2.inner_def] at e
  refine (integral_congr_ae ?_).trans e
  filter_upwards [Lp.coeFn_sub F P,hg.coeFn_toLp,hp] with x hx hy hz
  change F x = g x at hy
  simp only [RCLike.inner_apply,hx,Pi.sub_apply,hy,hz]

theorem off_individual (ht : Pres μ T) (hg : Measurable g) (bg : ∀ x, ‖g x‖ ≤ 1)
    (h : OffKronecker μ T g) : μ[g|individualField μ T] =ᵐ[μ] 0 := by
  let U := fun _ : Unit => T
  have h2 : MemLp g 2 μ := MemLp.of_bound hg.aestronglyMeasurable 1 (ae_of_all μ bg)
  let F := h2.toLp g
  let P : Lp ℂ 2 μ := condExpL2 ℂ ℂ (eigenField_le μ U) F
  have hp : ⇑P =ᵐ[μ] μ[g|individualField μ T] :=
    h2.condExpL2_ae_eq_condExp (𝕜 := ℂ) (eigenField_le μ U)
  have mp : AEStronglyMeasurable[individualField μ T] P μ :=
    stronglyMeasurable_condExp.aestronglyMeasurable.congr hp.symm
  have hz : P = 0 := by
    by_contra hn
    have pf : 0 < ‖F‖ := by
      apply norm_pos_iff.mpr
      intro e
      apply hn
      simp [P,e]
    let δ := ‖P‖ ^ 2 / ‖F‖
    have hδ : 0 < δ := div_pos (sq_pos_of_pos (norm_pos_iff.mpr hn)) pf
    obtain ⟨w,hw,small⟩ := individual_condExp_poly ht h2 (δ^2) (sq_pos_of_pos hδ)
    let W := Convergence.element μ w
    have hW : ⇑W =ᵐ[μ] w := Convergence.element_ae hw.bm
    have close : ‖P-W‖ < δ := by
      rw [← dist_eq_norm,Convergence.dist_integral hp hW]
      exact (Real.sqrt_lt' hδ).mpr small
    have zero : ⟪F,W⟫_ℂ = 0 := by
      rw [L2.inner_def]
      refine (integral_congr_ae ?_).trans (h.pair_approx ht hg bg hw.approx)
      filter_upwards [h2.coeFn_toLp,hW] with x hx hy
      change F x = g x at hx
      rw [RCLike.inner_apply,hx,hy]
    have same : ⟪P,P⟫_ℂ = ⟪F,P⟫_ℂ :=
      inner_condExpL2_eq_inner_fun (𝕜 := ℂ) (eigenField_le μ U) F P mp
    have bad := (norm_inner_le_norm F (P-W) (𝕜 := ℂ)).trans_lt
      (mul_lt_mul_of_pos_left close pf)
    rw [inner_sub_right,zero,sub_zero,← same,inner_self_eq_norm_sq_to_K,norm_pow,
      RCLike.norm_ofReal,abs_norm] at bad
    exact lt_irrefl _ (bad.trans_eq (mul_div_cancel₀ _ pf.ne'))
  refine hp.symm.trans ?_
  rw [hz]
  exact Lp.coeFn_zero ℂ 2 μ

end Dynamics.JointRotation.Sequences
