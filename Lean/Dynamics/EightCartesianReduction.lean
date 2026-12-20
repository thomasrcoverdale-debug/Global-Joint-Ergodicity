import Dynamics.EightCartesianSlot

/-! # Reduction for a weighted one-coordinate correlation
An application of (16) to a tuple padded by ones. -/
open Filter MeasureTheory Topology Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation.Cartesian
open Diagonal Recurrence
set_option maxHeartbeats 1600000

variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {ρ : ℕ → Times ι → ℝ} {U : ι → Equiv.Perm X} {T : Equiv.Perm X}
    {f g : X → ℂ} {w : Times ι → ℂ} {A : ℝ} {i : ι}

omit [Fintype ι] in
theorem compare (hl : ∀ n, Law (ρ n)) (ht : Pres μ T) (hf : BM f) (hg : BM g)
    (ha : 0 ≤ A) (hw : ∀ m, ‖w m‖ ≤ A)
    (small : Tendsto (fun n => ∑' m, ρ n m *
      ‖point μ T f f (m i) - point μ T f g (m i)‖) atTop (𝓝 0)) :
    Tendsto (fun n => sample μ T f f i (ρ n) w - sample μ T f g i (ρ n) w)
      atTop (𝓝 0) := by
  obtain ⟨B,hb,bf⟩ := hf.2
  have lim := small.const_mul A
  rw [mul_zero] at lim
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) lim
  let E := fun m : Times ι => point μ T f f (m i) - point μ T f g (m i)
  let D := B * (∫ x, ‖f x‖ ∂μ) + B * (∫ x, ‖g x‖ ∂μ)
  have b (m) : ‖E m‖ ≤ D := (norm_sub_le _ _).trans
    (add_le_add (point_le ht bf hf _) (point_le ht bf hg _))
  have s : Summable (fun m => ρ n m * ‖E m‖) :=
    Summable.of_nonneg_of_le (fun m => mul_nonneg ((hl n).1 m) (norm_nonneg _))
      (fun m => mul_le_mul_of_nonneg_left (b m) ((hl n).1 m)) ((hl n).2.summable.mul_right D)
  have h₁ := (bounded_sum (hl n) (weighted_le (i := i) ht bf hf ha hw)).1.of_norm
  have h₂ := (bounded_sum (hl n) (weighted_le (i := i) ht bf hg ha hw)).1.of_norm
  unfold sample expect
  rw [← h₁.tsum_sub h₂,← tsum_mul_left]
  refine (norm_tsum_le_tsum_norm (h₁.sub h₂).norm).trans
    ((h₁.sub h₂).norm.tsum_le_tsum ?_ (s.mul_left A))
  intro m
  simp only [Pi.sub_apply,← mul_sub,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg ((hl n).1 m),E]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_right (hw m) (mul_nonneg ((hl n).1 m) (norm_nonneg _))

theorem coordinate_limit (hl : ∀ n, Law (ρ n)) (ac : SubsequenceAC ρ)
    (he : ∀ j, Ergodic (U j) μ) (hi : ∀ j, Measurable ⇑(U j)⁻¹)
    (co : ∀ j k, Commute (U j) (U k)) (hf : BM f)
    (ha : 0 ≤ A) (hw : ∀ m, ‖w m‖ ≤ A) {c : ℂ}
    (h : ∀ z ∈ eigenSet μ (U i),
      Tendsto (fun n => expect (ρ n) (fun t => w t * (z : ℂ) ^ t i)) atTop
        (𝓝 (if z = 1 then c else 0))) :
    Tendsto (fun n => sample μ (U i) f f i (ρ n) w) atTop
      (𝓝 (c * (∫ x, f x ∂μ) * conj (∫ x, f x ∂μ))) := by
  have hu j := Pres.of_ergodic (he j) (hi j)
  obtain ⟨b,v,_,mv,bv,ef⟩ := normalize_bm hf
  let p := fun x => b * project μ U v x
  have hp : Approx μ (U i) p := Join.app_mul (project_approx he hi co i v) b
  have ep : μ[f|eigenField μ U] =ᵐ[μ] p := by
    rw [ef]
    refine (condExp_smul (μ := μ) b v (eigenField μ U)).trans ?_
    filter_upwards [project_ae (μ := μ) U mv bv] with x hx
    simp only [p,Pi.smul_apply,smul_eq_mul,hx]
  have mean : (∫ x, p x ∂μ) = ∫ x, f x ∂μ :=
    (integral_congr_ae ep.symm).trans (integral_condExp (eigenField_le μ U))
  let pad := fun (r : X → ℂ) (j : ι) x => if j = i then r x else 1
  let u := fun x => conj (f x)
  have bu : BM u := by
    obtain ⟨mf,B,hb,bf⟩ := hf
    exact ⟨Complex.continuous_conj.measurable.comp mf,B,hb,fun x => by simpa [u] using bf x⟩
  have bp (j) : BM (pad f j) := by
    by_cases hj : j = i
    · simpa [pad,hj] using hf
    · exact ⟨by simp [pad,hj],1,zero_le_one,fun _ => by simp [pad,hj]⟩
  have pe (j) : μ[pad f j|eigenField μ U] =ᵐ[μ] pad p j := by
    by_cases hj : j = i
    · simpa [pad,hj] using ep
    · simp [pad,hj,condExp_const (μ := μ) (eigenField_le μ U)]
  have eq (r : X → ℂ) : corr μ U u (pad r) = fun m => point μ (U i) f r (m i) := by
    funext m
    simp only [corr,point,u,pad,tensor,prod_ite_eq',mem_univ,if_true]
    exact integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
  have small := equation16 hl ac he hi co (BM.essential bu) (fun j => BM.essential (bp j))
  rw [corr_congr hu (Filter.EventuallyEq.rfl (f := u)) pe,eq f,eq p] at small
  have diff := compare hl (hu i) hf hp.1 ha hw small
  have lim := sample_limit hl (he i) (hu i) hf hp ha hw h
  rw [mean] at lim
  simpa only [sub_add_cancel,zero_add] using diff.add lim

end Dynamics.JointRotation.Cartesian
