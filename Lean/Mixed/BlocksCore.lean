import Dynamics.EightFamiliesRepeated
import Dynamics.EightFamiliesPowers
import Dynamics.EightPhases

/-! # The scalar product test on a standard invertible system

Extract the scalar consequence of v8's repeated-map theorem for the likelihood products.
Only one real-valued observable is used; the coefficients may differ in each position.
-/
open Filter MeasureTheory MeasurableSpace Finset Topology
open scoped Classical ComplexConjugate InnerProductSpace
open Dynamics.JointRotation Dynamics.JointRotation.Convergence Dynamics.JointRotation.Sequences
noncomputable section
namespace Mixed
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 2000

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

private theorem affine_cond {S : X → X} {h : X → ℝ} (hi : Integrable h μ)
    (hz : μ[h|invariants S] =ᵐ[μ] 0) (c : ℝ) :
    μ[fun x => ((1 + c*h x : ℝ) : ℂ)|invariants S] =ᵐ[μ] fun _ => (1:ℂ) := by
  have hfi : Integrable (fun x => (1:ℝ) + c*h x) μ :=
    (integrable_const _).add (hi.const_mul _)
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (invariants_le S) hfi.ofReal
    (fun _ _ _ => (integrable_const _).integrableOn) ?_ aestronglyMeasurable_const
  intro s hs _
  have z : (∫ x in s, h x ∂μ) = 0 := by
    rw [← setIntegral_condExp (invariants_le S) hi hs, integral_congr_ae
       (ae_restrict_of_ae hz)]
    simp
  rw [integral_complex_ofReal, integral_add (integrable_const _) (hi.const_mul c).integrableOn,
    integral_const_mul, z]
  simp

private theorem scalar_limit {F : ℕ → X → ℂ} {g : X → ℂ}
    (lim : Tendsto (fun N => element μ (F N)) atTop (𝓝 (element μ g)))
    (hb : ∀ N, BM (F N)) (hg : g =ᵐ[μ] fun _ => (1:ℂ)) :
    Tendsto (fun N => ∫ x, F N x ∂μ) atTop (𝓝 (1:ℂ)) := by
  let u := element μ (fun _ => (1:ℂ))
  have hu : ⇑u =ᵐ[μ] fun _ => (1:ℂ) := element_ae ⟨measurable_const,1,zero_le_one,
    fun _ => norm_one.le⟩
  have eg : element μ g = u := by
    have mem : MemLp g 2 μ := (memLp_congr_ae hg).mpr (memLp_const _)
    rw [element, dif_pos mem]
    exact Lp.ext (mem.coeFn_toLp.trans (hg.trans hu.symm))
  have eq {f : X → ℂ} (e : ⇑(element μ f) =ᵐ[μ] f) :
      ⟪u,element μ f⟫_ℂ = ∫ x, f x ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hu,e] with x hx he
    rw [RCLike.inner_apply, hx, he, map_one, mul_one]
  have L : Tendsto (fun N => ⟪u,element μ (F N)⟫_ℂ) atTop
      (𝓝 ⟪u,element μ g⟫_ℂ) := tendsto_const_nhds.inner lim
  have eN (N) := eq (element_ae (μ := μ) (hb N))
  have el : ⟪u,element μ g⟫_ℂ = 1 := by rw [eg]; exact (eq hu).trans (by simp)
  simp_rw [eN,el] at L
  exact L

theorem invertible_test [StandardBorelSpace X] {m : ℕ} (d : ℕ → ℕ)
    (hd : AllPhases (fun (j : Fin m) n => (d (n + j.val) : ℤ))) (b : Fin m → ℝ)
    (S : Equiv.Perm X) (hs : Pres μ S) {h : X → ℝ} (mh : Measurable h)
    (bh : ∀ x, |h x| ≤ 1) (hz : μ[h|invariants S] =ᵐ[μ] 0) :
    Tendsto (fun N : ℕ => ∫ x, (∑ n ∈ range N,
      ∏ j, (1 + b j * h ((⇑S)^[d (n+1+j.val)] x))) / (N:ℝ) ∂μ)
      atTop (𝓝 1) := by
  let a : Fin m → ℕ → ℤ := fun j n => d (n + j.val)
  let f : Fin m → X → ℂ := fun j x => ↑(1 + b j*h x : ℝ)
  have hb (j) : BM (f j) := by
    refine ⟨(measurable_const.add (measurable_const.mul mh)).complex_ofReal,
      1 + |b j|, by positivity, fun x => ?_⟩
    rw [show f j x = ↑(1+b j*h x : ℝ) by rfl, Complex.norm_real, Real.norm_eq_abs]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_one]
    exact add_le_add_left (mul_le_of_le_one_right (abs_nonneg _) (bh x)) _
  have hi : Integrable h μ :=
    (integrable_const (1:ℝ)).mono' mh.aestronglyMeasurable
      (ae_of_all μ fun x => by simpa only [Real.norm_eq_abs] using bh x)
  have hg : (fun x => ∏ j, μ[f j|invariants S] x) =ᵐ[μ] fun _ => (1:ℂ) := by
    filter_upwards [ae_all_iff.mpr fun j => affine_cond hi hz (b j)] with x hx
    exact prod_eq_one fun j _ => hx j
  have ms : Measurable ⇑S := by simpa using (hs 1).measurable
  have mi : Measurable ⇑S⁻¹ := by simpa using (hs (-1)).measurable
  have hv := single_invariant (a := a) ((allPhases_iff _).mp hd) hs hb
  have t := scalar_limit (F := plain a (fun _ => S) f) hv
    (Residues.plain_bm a (fun _ => ms) (fun _ => mi) hb) hg
  have L := (Complex.continuous_re.tendsto _).comp t
  simpa only [Function.comp_def,plain,tensor,rows,a,f,zpow_natCast,Equiv.Perm.coe_pow,
    ← Complex.ofReal_prod,← Complex.ofReal_sum,← Complex.ofReal_natCast,
    ← Complex.ofReal_div,integral_complex_ofReal,Complex.ofReal_re,Complex.one_re] using L

end Mixed
