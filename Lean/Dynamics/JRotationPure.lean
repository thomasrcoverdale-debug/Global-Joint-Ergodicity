import Dynamics.JRotationEigen
import Mathlib.Dynamics.Ergodic.Function
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
open Filter MeasureTheory Topology
noncomputable section
namespace Dynamics.JointRotation
variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

variable {r : (ι → ℤ) → ℝ} {U : ι → Equiv.Perm X} {f : ι → X → ℂ}

variable {ρ : ℕ → (ι → ℤ) → ℝ}

open Function

/-- Extend a limit in a single coordinate to its bounded L¹ closure. -/
theorem good_slot [DecidableEq ι] (hl : ∀ n, Law (ρ n)) (hu : ∀ j, Pres μ (U j))
    (hf : ∀ j, BM (f j)) (i : ι) (hi : Approx μ (U i) (f i))
    (hstep : ∀ g, Eigen μ (U i) g → Good μ ρ U (update f i g)) : Good μ ρ U f := by
  have hpoly : ∀ g, Poly μ (U i) g → Good μ ρ U (update f i g) := by
    intro g p
    induction p with
    | atom h => exact hstep _ h
    | add h k p q =>
      unfold Good at p q ⊢
      refine squeeze_zero (fun n => err_ge _ _ _ _)
        (fun n => (hl n).err_add hu hf i h.bm k.bm) ?_
      simpa only [add_zero] using p.add q
  choose B hb hB using fun j => (hf j).2
  let D := (∏ j ∈ Finset.univ.erase i, B j) * 2
  have hd : 0 ≤ D := mul_nonneg (Finset.prod_nonneg (fun j _ => hb j)) (by norm_num)
  have hd' : 0 < D + 1 := by positivity
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨w,hw,hclose⟩ := hi.2 (ε / 2 / (D + 1)) (by positivity)
  have hsmall : D * (∫ x, ‖f i x - w x‖ ∂μ) < ε / 2 := by
    have hn : 0 ≤ (∫ x, ‖f i x - w x‖ ∂μ) := integral_nonneg fun _ => norm_nonneg _
    have hq := (lt_div_iff₀ hd').mp hclose
    linarith
  have hs := Metric.tendsto_nhds.mp (hpoly w hw) (ε / 2) (by positivity)
  filter_upwards [hs] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (err_ge _ _ _ _)] at hn ⊢
  have htri := (hl n).err_add hu hf i hw.bm ((hf i).sub hw.bm)
  rw [add_sub_cancel,update_eq_self] at htri
  have hbound := (hl n).err_bound hu B hb hB i ((hf i).sub hw.bm)
  exact htri.trans_lt ((add_lt_add hn (hbound.trans_lt hsmall)).trans_eq (add_halves ε))

/-- The proof uses a separate eigenfunction approximation for each input, with
no joint eigenspace, common rotation or commutation hypothesis. -/
theorem good_approx (hl : ∀ n, Law (ρ n))
    (hF : ∀ θ : ι → Circle, θ ≠ 1 → Tendsto (fun n => fourier (ρ n) θ) atTop (𝓝 0))
    (hu : ∀ i, Pres μ (U i)) (he : ∀ i, Ergodic (U i) μ)
    (hf : ∀ i, Approx μ (U i) (f i)) : Good μ ρ U f := by
  classical
  suffices hh : ∀ S : Finset ι, ∀ y : ι → X → ℂ,
      (∀ i, Approx μ (U i) (y i)) → (∀ i ∉ S, Eigen μ (U i) (y i)) → Good μ ρ U y by
    exact hh Finset.univ f hf (by simp)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro y _ hy
    exact good_eigen hl hF hu he (fun i => hy i (by simp))
  | @insert i S _ ih =>
    intro y hy ha
    apply good_slot hl hu (fun j => (hy j).1) i (hy i)
    intro g hg
    apply ih
    · intro j
      by_cases h : j = i
      · rw [h,update_self]
        exact (Poly.atom hg).approx
      · rw [update_of_ne h]
        exact hy j
    · intro j hj
      by_cases h : j = i
      · rw [h,update_self]
        exact hg
      · rw [update_of_ne h]
        exact ha j (by simp [hj,h])

/-- Uniform boundedness of the averages turns the L¹ conclusion into L². -/
theorem Good.sq (h : Good μ ρ U f) (hl : ∀ n, Law (ρ n)) (hu : ∀ i, Pres μ (U i))
    (hf : ∀ i, BM (f i)) :
    Tendsto (fun n => ∫ x, ‖average (ρ n) U f x - target μ f‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  choose B _ hB using fun i => (hf i).2
  let C := (∏ i, B i) + ‖target μ f‖
  have hd (n) : (∫ x, ‖average (ρ n) U f x - target μ f‖ ^ 2 ∂μ) ≤ C * err μ (ρ n) U f := by
    unfold err
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all μ fun x => sq_nonneg _)
      (((hl n).int hu hf).const_mul C) (ae_of_all μ fun x => ?_)
    dsimp only
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right
      ((norm_sub_le _ _).trans (add_le_add ((hl n).sum_bound hB U x).2 le_rfl))
      (norm_nonneg _)
  refine squeeze_zero (fun n => integral_nonneg fun _ => sq_nonneg _) hd ?_
  unfold Good at h
  simpa using h.const_mul C

/-- Theorem A in the pure point case, allowing arbitrary sampling supports. -/
theorem pure_point (hl : ∀ n, Law (ρ n))
    (hF : ∀ θ : ι → Circle, θ ≠ 1 → Tendsto (fun n => fourier (ρ n) θ) atTop (𝓝 0))
    (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (hf : ∀ i, Approx μ (U i) (f i)) :
    Tendsto (fun n => ∫ x, ‖average (ρ n) U f x - ∏ i, ∫ y, f i y ∂μ‖ ^ 2 ∂μ)
      atTop (𝓝 0) := by
  have hu i := Pres.of_ergodic (he i) (hi i)
  exact (good_approx hl hF hu he hf).sq hl hu fun i => (hf i).1

