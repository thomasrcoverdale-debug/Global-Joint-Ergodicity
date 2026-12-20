import Dynamics.EightCartesianBasic
import Dynamics.AdvanceFlagship
import Dynamics.NextTests

/-! # Cartesian weak convergence forces spectral cancellation

The tensor of nonzero eigenfunctions is nonzero on the product space,
even if eigenfunctions for distinct transformations have disjoint
supports in the original space. A nontrivial coordinate makes this
tensor orthogonal to the constants. No ergodicity assumption is used. -/
open MeasureTheory Filter Topology
open scoped Classical InnerProductSpace
noncomputable section
namespace Dynamics.JointRotation.Cartesian
open Convergence

set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 2200
variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ} {z : ι → Circle}

omit [Fintype ι] in
private theorem choose_eigen {T : Equiv.Perm X} {w : Circle} (h : w ∈ eigenSet μ T) :
    ∃ g : X → ℂ, BM g ∧ ¬ (g =ᵐ[μ] (fun _ => (0:ℂ))) ∧
      ∀ n : ℤ, ∀ᵐ x ∂μ, g ((T ^ n) x) = (w : ℂ)^n * g x := by
  rcases h with rfl|h
  · refine ⟨fun _ => 1,⟨measurable_const,1,zero_le_one,fun _ => norm_one.le⟩,?_,?_⟩
    · intro e
      exact one_ne_zero e.exists.choose_spec
    · simp
  · exact h

private theorem product_vector (hu : ∀ i, Pres μ (U i)) (hz : z ∈ eigenProduct μ U)
    (ne : z ≠ 1) :
    ∃ v : Lp ℂ 2 (spaceLaw ι μ), v ≠ 0 ∧ target v = 0 ∧
      ∀ t, element (spaceLaw ι μ) (v ∘ move U t) = phase z t • v := by
  choose f bf nf eig using fun i => choose_eigen (hz i)
  let F (x : ι → X) := ∏ i, f i (x i)
  have b : BM F := by
    apply prod_bm (f := fun i (x : ι → X) => f i (x i))
    intro i
    obtain ⟨hm,B,hB,bound⟩ := bf i
    exact ⟨hm.comp (measurable_pi_apply _),B,hB,fun x => bound (x i)⟩
  let v := element (spaceLaw ι μ) F
  have ev : ⇑v =ᵐ[spaceLaw ι μ] F := element_ae b
  refine ⟨v,?_,?_,?_⟩
  · have factor (i : ι) : ‖element μ (f i)‖ ^ 2 = ∫ x, ‖f i x‖ ^ 2 ∂μ := square_norm (element_ae (bf i))
    have nz (i : ι) : (∫ x, ‖f i x‖ ^ 2 ∂μ) ≠ 0 := by
      rw [← factor]
      apply pow_ne_zero
      apply norm_ne_zero_iff.mpr
      intro he
      have eq := element_ae (μ := μ) (bf i)
      rw [he] at eq
      exact nf i (eq.symm.trans (Lp.coeFn_zero ℂ 2 μ))
    have sq : ‖v‖^2 = ∏ i, ∫ x, ‖f i x‖ ^ 2 ∂μ := by
      rw [square_norm ev]
      simp only [F,norm_prod,← Finset.prod_pow]
      exact @integral_fintype_prod_eq_prod ℝ _ ι _ (fun _ => X) (fun i x => ‖f i x‖^2)
        (fun _ => ⟨μ⟩) (fun _ => show SigmaFinite μ from inferInstance)
    intro e
    apply Finset.prod_ne_zero_iff.mpr (fun i (_ : i ∈ Finset.univ) => nz i)
    simpa [e] using sq.symm
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
    have zero : (∫ x, v x ∂spaceLaw ι μ) = 0 := by
      rw [integral_congr_ae ev]
      have fac : (∫ x, F x ∂spaceLaw ι μ) = ∏ j, ∫ x, f j x ∂μ :=
        @integral_fintype_prod_eq_prod ℂ _ ι _ (fun _ => X) f
          (fun _ => ⟨μ⟩) (fun _ => show SigmaFinite μ from inferInstance)
      exact fac.trans (Finset.prod_eq_zero (Finset.mem_univ i)
        (Eigen.zero_mean (hu i) (g := f i) (z := z i) hi (eig i)))
    unfold target
    rw [zero]
    apply Lp.ext
    exact (element_ae (μ := spaceLaw ι μ) (g := fun _ => (0:ℂ))
      ⟨measurable_const,0,le_rfl,fun _ => norm_zero.le⟩).trans (Lp.coeFn_zero _ _ _).symm
  · intro t
    have pres := move_pres hu t
    have reg : MemLp (v ∘ move U t) 2 (spaceLaw ι μ) :=
      (Lp.memLp v).comp_measurePreserving pres
    rw [element,dif_pos reg]
    apply Lp.ext
    have all : ∀ᵐ x ∂spaceLaw ι μ, ∀ i,
        f i ((U i ^ t i) (x i)) = (z i : ℂ)^t i * f i (x i) :=
      ae_all_iff.mpr fun i =>
        (Measure.tendsto_eval_ae_ae (μ := fun _ : ι => μ) (i := i)).eventually (eig i (t i))
    filter_upwards [reg.coeFn_toLp,Lp.coeFn_smul (phase z t) v,ev,
      pres.quasiMeasurePreserving.tendsto_ae.eventually ev,all] with x hx hs he hd ha
    rw [hx,hs,Pi.smul_apply,Function.comp_apply,hd,he]
    simp only [F,move,ha,Finset.prod_mul_distrib,phase,smul_eq_mul]

theorem necessary (hl : ∀ n, Law (ρ n)) (hu : ∀ i, Pres μ (U i)) (hw : Weak μ U ρ) :
    CancelsOn (eigenProduct μ U) ρ := by
  intro z hz ne
  obtain ⟨v,nz,zero,act⟩ := product_vector hu hz ne
  have eq (n : ℕ) : op μ U (ρ n) v = fourier (ρ n) z • v := by
    have sm : Summable fun t => (ρ n t : ℂ) * phase z t :=
      (bounded_sum (q := ρ n) (hl n) (f := phase z) (fun t => (phase_norm z t).le)).1.of_norm
    unfold op
    simp_rw [act,smul_smul]
    exact sm.tsum_smul_const v
  have h := hw v v
  simp_rw [eq,zero,inner_zero_right,inner_smul_right] at h
  have hne : ⟪v,v⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr nz
  simpa only [mul_div_cancel_right₀ _ hne,zero_div] using h.div_const ⟪v,v⟫_ℂ

end Dynamics.JointRotation.Cartesian
