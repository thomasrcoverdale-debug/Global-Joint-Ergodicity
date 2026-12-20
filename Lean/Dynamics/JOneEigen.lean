import Dynamics.JOneBase

/-! A centered observable in one arbitrary slot. Eigenfunctions in the
other slots reduce the multiple average to a single twisted average. -/

open Filter MeasureTheory Topology Finset
noncomputable section
namespace Dynamics.JointRotation

variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
variable {U : ι → Equiv.Perm X} {f : ι → X → ℂ} {ρ : ℕ → (ι → ℤ) → ℝ}

omit [IsProbabilityMeasure μ] in
private theorem bm_tilt {r : Times ι → ℝ} (hl : Law r) (i : ι) (θ : ι → Circle)
    {V : Equiv.Perm X} (hv : Pres μ V) {g : X → ℂ} (hg : BM g) :
    BM (tilted r i θ V g) := by
  obtain ⟨hm,B,hB,hb⟩ := hg
  let F (m : Times ι) (x : X) := phase θ m * g ((V ^ m i) x)
  have meas (m : Times ι) : Measurable (F m) :=
    measurable_const.mul (hm.comp (hv (m i)).measurable)
  have bd (x : X) (m : Times ι) : ‖F m x‖ ≤ B := by
    unfold F
    rw [norm_mul,phase_norm,one_mul]
    exact hb _
  have hs (x : X) := bounded_sum (q := r) hl (f := fun m => F m x) (bd x)
  refine ⟨?_,B,hB,fun x => (hs x).2⟩
  exact measurable_of_tendsto_metrizable' (atTop : Filter (Finset (Times ι)))
    (fun s => s.measurable_sum (fun m _ => measurable_const.mul (meas m)))
    (tendsto_pi_nhds.mpr (fun x => (hs x).1.of_norm.hasSum))

omit [IsProbabilityMeasure μ] in
private theorem eigen_factor [DecidableEq ι] (i : ι)
    (h : ∀ j, j ≠ i → Eigen μ (U j) (f j)) :
    ∃ θ : ι → Circle, θ i = 1 ∧ ∀ᵐ x ∂μ, ∀ r : Times ι → ℝ,
      average r U f x =
        (∏ j ∈ univ.erase i, f j x) * tilted r i θ (U i) (f i) x := by
  have modes (j : ι) : ∃ z : Circle, (j = i → z = 1) ∧
      ∀ n : ℤ, ∀ᵐ x ∂μ, j ≠ i → f j ((U j ^ n) x) = (z : ℂ) ^ n * f j x := by
    by_cases hj : j = i
    · exact ⟨1,fun _ => rfl,fun _ => ae_of_all μ fun _ hc => (hc hj).elim⟩
    obtain ⟨z,hz⟩ := (h j hj).2
    exact ⟨z,fun e => (hj e).elim,fun n => (hz n).mono (fun _ hx _ => hx)⟩
  choose θ hi he using modes
  refine ⟨θ,hi i rfl,?_⟩
  have hs : ∀ᵐ x ∂μ, ∀ j (n : ℤ), j ≠ i →
      f j ((U j ^ n) x) = (θ j : ℂ) ^ n * f j x :=
    ae_all_iff.mpr fun j => ae_all_iff.mpr (he j)
  filter_upwards [hs] with x hx
  intro r
  unfold average tilted
  rw [← tsum_mul_left]
  refine tsum_congr fun m => ?_
  have hp : (∏ j ∈ univ.erase i, f j ((U j ^ m j) x)) =
      ∏ j ∈ univ.erase i, ((θ j : ℂ) ^ m j * f j x) :=
    prod_congr rfl fun j hj => hx j _ (mem_erase.mp hj).1
  have eq : phase θ m = ∏ j ∈ univ.erase i, (θ j : ℂ) ^ m j := by
    unfold phase
    rw [← prod_erase_mul univ _ (mem_univ i),hi i rfl,Circle.coe_one,one_zpow,mul_one]
  rw [← prod_erase_mul univ _ (mem_univ i),hp,prod_mul_distrib,eq]
  ring

theorem good_one_eigen (hl : ∀ n, Law (ρ n)) (_hc : Cancels ρ)
    (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (i : ι) (hf : ∀ j, BM (f j)) (h : ∀ j, j ≠ i → Eigen μ (U j) (f j))
    (zero : (∫ x, f i x ∂μ) = 0)
    (tilt : ∀ θ : ι → Circle, θ i = 1 →
      Tendsto (fun n => ∫ x, ‖tilted (ρ n) i θ (U i) (f i) x‖ ∂μ) atTop (𝓝 0)) :
    Good μ ρ U f := by
  classical
  obtain ⟨θ,hiθ,fac⟩ := eigen_factor i h
  choose B _ hb using fun j => (hf j).2
  let D := ∏ j ∈ univ.erase i, B j
  have hz : target μ f = 0 := prod_eq_zero (mem_univ i) zero
  have bd (n : ℕ) : err μ (ρ n) U f ≤
      D * ∫ x, ‖tilted (ρ n) i θ (U i) (f i) x‖ ∂μ := by
    have ht := bm_tilt (hl n) i θ (Pres.of_ergodic (he i) (hi i)) (hf i)
    unfold err
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all μ fun _ => norm_nonneg _)
      ((ht.int.norm).const_mul D) ?_
    filter_upwards [fac] with x hx
    rw [hz,sub_zero,hx,norm_mul,norm_prod]
    exact mul_le_mul_of_nonneg_right
      (prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => hb j _)) (norm_nonneg _)
  refine squeeze_zero (fun _ => err_ge _ _ _ _) bd ?_
  simpa only [mul_zero] using (tilt θ hiθ).const_mul D

end Dynamics.JointRotation
