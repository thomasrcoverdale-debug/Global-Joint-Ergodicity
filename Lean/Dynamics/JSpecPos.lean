import Dynamics.JSpecBase

/-! Positive definiteness of the commuting two-time correlation.
The second coordinate acts with the inverse sign in the orbit model.
The proof expands the full quadratic form as an integral of a square. -/

open Filter MeasureTheory Finset
open scoped ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation

variable {X : Type} [MeasurableSpace X]

private theorem shift_integral (μ : Measure X) {U : Equiv.Perm X} (hu : Pres μ U)
    (m : ℤ) (f : X → ℂ) : (∫ x, f ((U ^ m) x) ∂μ) = ∫ x, f x ∂μ := by
  let e : X ≃ᵐ X := ⟨U ^ m,(hu m).measurable, by
    change Measurable ⇑(U ^ m)⁻¹
    rw [← zpow_neg]
    exact (hu _).measurable⟩
  exact (hu m).integral_comp e.measurableEmbedding f

private theorem bm_shift {f : X → ℂ} (hf : BM f) {T : X → X} (ht : Measurable T) :
    BM (fun x => f (T x)) := by
  obtain ⟨hm,B,hB,hb⟩ := hf
  exact ⟨hm.comp ht,B,hB,fun x => hb _⟩

private theorem bm_pair (μ : Measure X) [IsProbabilityMeasure μ] {f g : X → ℂ}
    (hf : BM f) (hg : BM g) : Integrable (fun x => f x * conj (g x)) μ := by
  obtain ⟨hm,B,hB,hb⟩ := hf
  obtain ⟨hn,C,_,hc⟩ := hg
  have meas : Measurable (fun x => f x * conj (g x)) :=
    hm.mul (Complex.continuous_conj.measurable.comp hn)
  refine (integrable_const (B*C)).mono' meas.aestronglyMeasurable (ae_of_all μ ?_)
  intro x
  rw [norm_mul,RCLike.norm_conj]
  exact mul_le_mul (hb _) (hc _) (norm_nonneg _) hB

theorem corr_gram (μ : Measure X) {U V : Equiv.Perm X}
    (hu : Pres μ U) (hv : Pres μ V) (co : Commute U V)
    (f g : X → ℂ) (a b : ZZ) :
    corr2 μ U V f g (a-b) =
      ∫ x, f ((U^a.1) ((V^(-a.2)) x)) * conj (g ((U^b.1) ((V^(-b.2)) x))) ∂μ := by
  unfold corr2
  rw [← shift_integral μ hu b.1,← shift_integral μ hv (-a.2)]
  refine integral_congr_ae (ae_of_all μ fun x => ?_)
  simp only [Prod.fst_sub,Prod.snd_sub,← Equiv.Perm.mul_apply]
  rw [← mul_assoc,← zpow_add,sub_add_cancel,← mul_assoc,
    (co.symm.zpow_zpow (a.2-b.2) b.1).eq,mul_assoc,← zpow_add,
    show a.2-b.2 + -a.2 = -b.2 by omega]

private theorem gram_square (μ : Measure X) [IsProbabilityMeasure μ]
    (F : ZZ → X → ℂ) (hf : ∀ a, BM (F a)) (s : Finset ZZ) (z : ZZ → ℂ) :
    (∑ a ∈ s, ∑ b ∈ s, (z a * conj (z b)) * ∫ x, F a x * conj (F b x) ∂μ) =
      ((∫ x, ‖∑ a ∈ s, z a * F a x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
  let H (a b : ZZ) (x : X) := (z a * conj (z b)) * (F a x * conj (F b x))
  have hint (a b : ZZ) : Integrable (H a b) μ :=
    (bm_pair μ (hf a) (hf b)).const_mul _
  have exchange : (∫ x, ∑ a ∈ s, ∑ b ∈ s, H a b x ∂μ) =
      ∑ a ∈ s, ∑ b ∈ s, (z a * conj (z b)) * ∫ x, F a x * conj (F b x) ∂μ := by
    rw [integral_finset_sum s (fun a _ => integrable_finset_sum s (fun b _ => hint a b))]
    refine sum_congr rfl fun a _ => ?_
    rw [integral_finset_sum s (fun b _ => hint a b)]
    simp only [H,integral_const_mul]
  rw [← exchange,← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all μ fun x => ?_)
  dsimp only
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,map_sum,sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  unfold H
  rw [map_mul,mul_mul_mul_comm]

theorem corr_pos (μ : Measure X) [IsProbabilityMeasure μ] {U V : Equiv.Perm X}
    (hu : Pres μ U) (hv : Pres μ V) (co : Commute U V)
    {f : X → ℂ} (hf : BM f) : QPos (corr2 μ U V f f) := by
  let F (a : ZZ) (x : X) := f ((U^a.1) ((V^(-a.2)) x))
  have hb (a : ZZ) : BM (F a) :=
    bm_shift (bm_shift hf (hu a.1).measurable) (hv (-a.2)).measurable
  intro s z
  simp_rw [corr_gram μ hu hv co]
  rw [gram_square μ F hb s z,Complex.ofReal_re]
  exact integral_nonneg fun _ => sq_nonneg _

theorem corr_symm (μ : Measure X) [IsProbabilityMeasure μ] {U V : Equiv.Perm X}
    (hu : Pres μ U) (hv : Pres μ V) (co : Commute U V)
    {f : X → ℂ} (_hf : BM f) (m : ZZ) :
    conj (corr2 μ U V f f m) = corr2 μ U V f f (-m) := by
  have a := corr_gram μ hu hv co f f m 0
  have b := corr_gram μ hu hv co f f 0 m
  rw [sub_zero] at a
  rw [zero_sub] at b
  rw [a,b,← integral_conj]
  refine integral_congr_ae (ae_of_all μ fun x => ?_)
  simp only [map_mul,starRingEnd_self_apply,mul_comm]

private theorem linear_bm {f g : X → ℂ} (hf : BM f) (hg : BM g) (c : ℂ) :
    BM (fun x => f x + c * g x) := by
  apply BM.add hf (g := fun x => c * g x)
  obtain ⟨hm,C,hC,hb⟩ := hg
  refine ⟨measurable_const.mul hm,‖c‖ * C, by positivity,fun x => ?_⟩
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)

private theorem polar_id (a b c d : ℂ) :
    a * conj d =
      (2:ℂ)⁻¹ * (((a+b) * conj (c+d) + Complex.I * ((a+Complex.I*b) * conj (c+Complex.I*d))) +
        (-(1+Complex.I)) * (a * conj c + b * conj d)) := by
  rw [eq_inv_mul_iff_mul_eq₀ (by norm_num : (2:ℂ) ≠ 0)]
  simp only [map_add,map_mul,Complex.conj_I]
  ring_nf
  rw [Complex.I_sq,Complex.I_pow_three]
  ring

/-- Polarization uses four centered self-correlations. Finite complex
linear combinations of their representing measures suffice. -/
theorem corr_polarize (μ : Measure X) [IsProbabilityMeasure μ] {U V : Equiv.Perm X}
    (hu : Pres μ U) (hv : Pres μ V)
    (auto : ∀ f : X → ℂ, BM f → (∫ x, f x ∂μ) = 0 → Represented (corr2 μ U V f f))
    (f g : X → ℂ) (hf : BM f) (hg : BM g)
    (zf : (∫ x, f x ∂μ) = 0) (zg : (∫ x, g x ∂μ) = 0) :
    Represented (corr2 μ U V f g) := by
  let h (c : ℂ) (x : X) := f x + c * g x
  have rep (c : ℂ) : Represented (corr2 μ U V (h c) (h c)) := by
    apply auto _ (linear_bm hf hg c)
    rw [integral_add hf.int (hg.int.const_mul c),integral_const_mul,zf,zg,mul_zero,add_zero]
  let diag (k : X → ℂ) := corr2 μ U V k k
  have eq : corr2 μ U V f g =
      (fun m => (2:ℂ)⁻¹ * ((diag (h 1) m + Complex.I * diag (h Complex.I) m) +
        (-(1+Complex.I)) * (diag f m + diag g m))) := by
    funext m
    have hi (k : X → ℂ) (hk : BM k) :
        Integrable (fun x => k ((U ^ m.1) x) * conj (k ((V ^ m.2) x))) μ :=
      bm_pair μ (bm_shift hk (hu m.1).measurable) (bm_shift hk (hv m.2).measurable)
    have h1 := hi (h 1) (linear_bm hf hg 1)
    have h2 := (hi (h Complex.I) (linear_bm hf hg Complex.I)).const_mul Complex.I
    have h3 := ((hi f hf).add'' (hi g hg)).const_mul (-(1+Complex.I))
    unfold diag corr2
    rw [← integral_const_mul,← integral_add h1 h2,← integral_add (hi f hf) (hi g hg),
      ← integral_const_mul,← integral_add (h1.add'' h2) h3,← integral_const_mul]
    refine integral_congr_ae (ae_of_all μ fun x => ?_)
    simp only [h,one_mul]
    exact polar_id _ _ _ _
  rw [eq]
  exact Represented.scale _ ((Represented.add (rep 1)
    (Represented.scale _ (rep Complex.I))).add
      (Represented.scale _ ((auto f hf zf).add (auto g hg zg))))

end Dynamics.JointRotation
