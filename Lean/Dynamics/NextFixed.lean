import Dynamics.NextEquivalence

/-! Fixed-system tests for convergence to the product of the means.
The weak and strong tests specify their limit, unlike Theorem B. -/
open MeasureTheory Filter Topology Finset
open scoped Classical InnerProductSpace
noncomputable section
namespace Dynamics.JointRotation.Convergence
open Diagonal Offset
variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ} {f : ι → X → ℂ}

def masses (q : Times ι → ℝ) : Times ι → ℂ := fun m => q m
def means (μ : Measure X) (f : ι → X → ℂ) := element μ (fun _ => target μ f)

def NormProduct (μ : Measure X) (U : ι → Equiv.Perm X) (ρ : ℕ → Times ι → ℝ) : Prop :=
  ∀ f : ι → X → ℂ, (∀ i, BM (f i)) →
    Tendsto (fun n => avg μ U f (masses (ρ n))) atTop (𝓝 (means μ f))

def WeakProduct (μ : Measure X) (U : ι → Equiv.Perm X) (ρ : ℕ → Times ι → ℝ) : Prop :=
  ∀ f : ι → X → ℂ, (∀ i, BM (f i)) → ∀ w : Lp ℂ 2 μ,
    Tendsto (fun n => ⟪w,avg μ U f (masses (ρ n))⟫_ℂ) atTop (𝓝 ⟪w,means μ f⟫_ℂ)

omit [IsProbabilityMeasure μ] in
theorem NormProduct.weak (h : NormProduct μ U ρ) : WeakProduct μ U ρ :=
  fun _ hf _ => tendsto_const_nhds.inner (h _ hf)

omit [Fintype ι] [MeasurableSpace X] in
theorem masses_dom {q : Times ι → ℝ} (hl : Law q) : Dom q 1 (masses q) := by
  refine ⟨hl,zero_le_one,fun m => ?_⟩
  simp [masses,Real.norm_of_nonneg (hl.1 m),abs_of_nonneg (hl.1 m)]

theorem means_ae : ⇑(means μ f) =ᵐ[μ] fun _ => target μ f :=
  element_ae ⟨measurable_const,‖target μ f‖,norm_nonneg _,fun _ => le_rfl⟩

theorem means_smul (g : ι → X → ℂ) (c : ι → ℂ) :
    means μ (fun i => c i • g i) = (∏ i, c i) • means μ g := by
  apply Lp.ext
  filter_upwards [means_ae (μ := μ) (f := fun i => c i • g i),means_ae (μ := μ) (f := g),
    Lp.coeFn_smul (∏ i, c i) (means μ g)] with x ha hb hc
  simp only [ha,hc,Pi.smul_apply,smul_eq_mul,hb,target,integral_const_mul,prod_mul_distrib]

theorem normProduct_of_uniform (red : UniformReduction μ U ρ)
    (hl : ∀ n, Law (ρ n)) (hc : CancelsOn (eigenProduct μ U) ρ)
    (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (co : ∀ i j, Commute (U i) (U j)) : NormProduct μ U ρ := by
  have hu i := Pres.of_ergodic (he i) (hi i)
  have d n := masses_dom (hl n)
  intro v hv
  choose c g _ hg bg eg using fun i => normalize_bm (hv i)
  have hb i : BM (g i) := ⟨hg i,1,zero_le_one,bg i⟩
  have eq : means μ v = (∏ i, c i) • means μ g := by
    rw [← means_smul,show v = fun i => c i • g i from funext eg]
  simp_rw [fun n => avg_scale (d n) hu hv hb (fun i => EventuallyEq.of_eq (eg i)),eq]
  suffices h : Tendsto (fun n => avg μ U g (masses (ρ n))) atTop (𝓝 (means μ g)) from
    tendsto_const_nhds.smul h
  apply norm_project_to red d hu hg bg
  let p := fun i => project μ U (g i)
  have hp (i) : Approx μ (U i) (p i) := project_approx he hi co i _
  have eqp : target μ p = target μ g := by
    apply prod_congr rfl
    intro i _
    exact (integral_congr_ae (project_ae (μ := μ) U (hg i) (bg i))).trans
      (integral_condExp (eigenField_le μ U))
  have lim := (good_actual_approx hl hc hu he hp).sq hl hu (fun i => (hp i).1)
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine (show Tendsto (fun n => Real.sqrt (∫ x, ‖average (ρ n) U p x - target μ p‖ ^ 2 ∂μ))
    atTop (𝓝 0) from by simpa using lim.sqrt).congr ?_
  intro n
  change Real.sqrt _ = dist (avg μ U p (masses (ρ n))) (means μ g)
  rw [dist_integral ((d n).rep hu (fun i => (hp i).1)) means_ae,eqp]
  rfl

omit [Fintype ι] in
theorem actual_of_mem {V : Equiv.Perm X} (ht : Pres μ V) {z : Circle}
    (h : z ∈ eigenSet μ V) : hasFreq μ V z := by
  rcases h with h | ⟨g,hg,hn,he⟩
  · subst z
    exact unit_frequency ht
  have hn' : element μ g ≠ 0 := by
    intro e
    have a := element_ae (μ := μ) hg
    rw [e] at a
    exact hn (a.symm.trans (Lp.coeFn_zero ℂ 2 μ))
  exact of_eigen_ae ht hn' (element_ae hg) (by simpa using he 1)

theorem WeakProduct.cancel (test : WeakProduct μ U ρ) (hl : ∀ n, Law (ρ n))
    (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹) :
    CancelsOn (eigenProduct μ U) ρ := by
  have hu i := Pres.of_ergodic (he i) (hi i)
  intro z hz hn
  choose v hv ev using fun i => actual_of_mem (hu i) (hz i)
  choose g mg bg ng eg using fun i => unit_eigen (he i) (hi i) (hv i) (ev i)
  have hb (i) : BM (g i) := ⟨mg i,1,zero_le_one,bg i⟩
  let w := element μ (fun x => ∏ i, g i x)
  have hw : ⟪w,w⟫_ℂ = 1 := by
    have h : ‖w‖^2 = (1:ℝ) := by
      rw [square_norm (element_ae (μ:=μ) (prod_bm hb))]
      have h' : (fun x => ‖∏ i, g i x‖ ^ 2) =ᵐ[μ] fun _ => (1:ℝ) := by
        filter_upwards [ae_all_iff.mpr ng] with x hx
        simp [norm_prod,hx]
      rw [integral_congr_ae h']
      simp
    rw [inner_self_eq_norm_sq_to_K]
    change (↑‖w‖:ℂ)^2 = 1
    rw [← Complex.ofReal_pow,h,Complex.ofReal_one]
  have hz' : ∃ i, z i ≠ 1 := by
    by_contra! h
    exact hn (funext h)
  obtain ⟨i,hz'⟩ := hz'
  have ht : target μ g = 0 := prod_eq_zero (mem_univ i) (Eigen.zero_mean (hu i) hz' (eg i))
  have hm : means μ g = 0 := by
    apply Lp.ext
    exact (means_ae.trans (EventuallyEq.of_eq (by rw [ht]; rfl))).trans (Lp.coeFn_zero ℂ 2 μ).symm
  have t := test g hb w
  rw [hm,inner_zero_right] at t
  refine t.congr fun n => ?_
  change ⟪w,avg μ U g (masses (ρ n))⟫_ℂ = coeff (masses (ρ n)) z
  rw [avg_eigen (masses_dom (hl n)) hu hb eg,inner_smul_right,hw,mul_one]

theorem fixed_tests (red : UniformReduction μ U ρ)
    (hl : ∀ n, Law (ρ n)) (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (co : ∀ i j, Commute (U i) (U j)) :
    (CancelsOn (eigenProduct μ U) ρ ↔ WeakProduct μ U ρ) ∧
      (WeakProduct μ U ρ ↔ NormProduct μ U ρ) := by
  have h hc := normProduct_of_uniform red hl hc he hi co
  exact ⟨⟨fun hc => (h hc).weak,fun w => w.cancel hl he hi⟩,
    ⟨fun w => h (w.cancel hl he hi),NormProduct.weak⟩⟩

end Dynamics.JointRotation.Convergence
