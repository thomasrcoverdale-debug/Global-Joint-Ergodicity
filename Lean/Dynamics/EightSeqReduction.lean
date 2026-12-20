import Dynamics.EightSeqCorrelation

/-! # Theorem B implies (16) on arbitrary essentially bounded representatives -/
open Filter MeasureTheory Topology Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Recurrence
open Diagonal Convergence Offset
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1800

variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}
    {f g : ι → X → ℂ} {f₀ g₀ : X → ℂ}

omit [IsProbabilityMeasure μ] in
theorem corr_congr (hu : ∀ i, Pres μ (U i)) (h₀ : f₀ =ᵐ[μ] g₀) (h : ∀ i, f i =ᵐ[μ] g i) :
    corr μ U f₀ f = corr μ U g₀ g := by
  funext m
  apply integral_congr_ae
  have eq (i : ι) : ∀ᵐ x ∂μ, f i ((U i ^ m i) x) = g i ((U i ^ m i) x) :=
    (hu i (m i)).quasiMeasurePreserving.ae (h i)
  filter_upwards [h₀,ae_all_iff.mpr eq] with x hx hy
  simp only [tensor,hx,hy]

theorem reduced (hl : ∀ n, Law (ρ n)) (hu : ∀ i, Pres μ (U i))
    (red : UniformReduction μ U ρ) (h₀ : BM f₀) (hf : ∀ i, BM (f i)) :
    Tendsto (fun n => ∑' m, ρ n m * ‖corr μ U f₀ f m -
        corr μ U f₀ (fun i => μ[f i|eigenField μ U]) m‖) atTop (𝓝 0) := by
  choose c v _ hv bv eq using fun i => normalize_bm (hf i)
  let p := fun i => c i • project μ U (v i)
  have ep (i) : (μ[f i|eigenField μ U]) =ᵐ[μ] p i := by
    rw [eq i]
    refine (condExp_smul (μ := μ) (c i) (v i) (eigenField μ U)).trans ?_
    filter_upwards [project_ae (μ := μ) U (hv i) (bv i)] with x hx
    simp only [p,Pi.smul_apply,hx]
  have hp (i) : BM (p i) := by
    refine ⟨measurable_const.mul (project_meas μ U (v i)),‖c i‖,norm_nonneg _,fun x => ?_⟩
    simp only [p,Pi.smul_apply,smul_eq_mul,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (project_bound _ _ _ _)
  rw [corr_congr hu (Filter.EventuallyEq.rfl (f := f₀)) ep]
  refine absolute_error hl hu h₀ hf hp (fun l d => ?_)
  refine (scaled_gap red d hf).congr (fun n => ?_)
  have he : ⇑(avg μ U p (l n)) =ᵐ[μ] raw (l n) U (fun i => μ[f i|eigenField μ U]) := by
    refine ((d n).rep hu hp).trans ?_
    filter_upwards [average_congr_all_weights hu ep] with x hx
    exact (hx (l n)).symm
  rw [dist_integral ((d n).rep hu hf) he]

/-- Absolute correlation error (16) for the systems of Theorem B. -/
theorem equation16 (hl : ∀ n, Law (ρ n)) (ac : SubsequenceAC ρ)
    (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (co : ∀ i j, Commute (U i) (U j)) (h₀ : EssentialTest μ f₀)
    (hf : ∀ i, EssentialTest μ (f i)) :
    Tendsto (fun n => ∑' m, ρ n m * ‖corr μ U f₀ f m -
        corr μ U f₀ (fun i => μ[f i|eigenField μ U]) m‖) atTop (𝓝 0) := by
  have hu i := Pres.of_ergodic (he i) (hi i)
  have red := (uniform_iff_essential hu).mpr (theorem_B hl ac he hi co).1
  obtain ⟨v,bv,ev⟩ := h₀.represent
  choose g bg eg using fun i => (hf i).represent
  have eg' i : μ[f i|eigenField μ U] =ᵐ[μ] μ[g i|eigenField μ U] := condExp_congr_ae (eg i)
  rw [corr_congr hu ev eg,corr_congr hu ev eg']
  exact reduced hl hu red bv bg

end Dynamics.JointRotation.Recurrence
