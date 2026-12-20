import Dynamics.EightAffineProjection

/-! # Conditional expectation of affine characters

A character with infinite dual orbit is orthogonal to every bounded
eigenfunction. Its coefficient against an eigenfunction has constant
modulus along the whole orbit, contradicting Bessel summability unless
it vanishes. The single-map density lemma then gives zero projection. -/
open MeasureTheory Filter Topology
open scoped Classical ComplexConjugate InnerProductSpace
noncomputable section
namespace Dynamics.JointRotation.Affine
open Diagonal

set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 2200
variable {K M G : Type} [AddCommGroup K] [MeasurableSpace K] [MeasurableAdd K]
    [CommGroup G] [AddCommGroup M] [DistribMulAction G M]
    {μ : Measure K} [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    {χ : M → K → Circle}

theorem paired_bessel (value : ∀ m x y, χ m (x+y) = χ m x * χ m y)
    (label : ∀ m n x, χ (m+n) x = χ m x * χ n x)
    (sep : ∀ m, m ≠ 0 → ∃ x, χ m x ≠ 1)
    (hf : ∀ v, Measurable (fun x => (χ v x : ℂ))) {g : K → ℂ} (bg : BM g) :
    Summable (fun v => ‖∫ x, (χ v x : ℂ) * conj (g x) ∂μ‖ ^ 2) := by
  have hv (v) : MemLp (fun x => (χ v x : ℂ)) 2 μ :=
    MemLp.of_bound (hf v).aestronglyMeasurable 1 (ae_of_all μ (fun _ => (Circle.norm_coe _).le))
  let F := fun v => (hv v).toLp _
  have hF (v) : F v =ᵐ[μ] (fun x => (χ v x : ℂ)) := (hv v).coeFn_toLp
  have ho : Orthonormal ℂ F := by
    rw [orthonormal_iff_ite]
    intro m n
    have eq : ⟪F m,F n⟫_ℂ = ∫ x, (χ n x : ℂ) * conj (χ m x : ℂ) ∂μ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hF m,hF n] with x hm hn
      rw [RCLike.inner_apply,hm,hn]
    rw [eq]
    by_cases he : m = n
    · subst n
      simp [Complex.mul_conj,Circle.normSq_coe]
    · rw [if_neg he,← affine_character_zero μ value sep (sub_ne_zero.mpr (Ne.symm he))]
      refine integral_congr_ae (ae_of_all μ fun x => ?_)
      change (χ n x : ℂ) * conj (χ m x : ℂ) = (χ (n-m) x : ℂ)
      rw [← Circle.coe_inv_eq_conj,← Circle.coe_mul]
      exact congrArg (fun z : Circle => (z : ℂ))
        (by rw [show χ n x = χ (n-m) x * χ m x by rw [← label,sub_add_cancel],mul_inv_cancel_right])
  obtain ⟨mg,B,_,hb⟩ := bg
  have hi : MemLp g 2 μ := MemLp.of_bound mg.aestronglyMeasurable B (ae_of_all _ hb)
  refine (ho.inner_products_summable (hi.toLp _)).congr (fun v => ?_)
  have eq : ⟪hi.toLp _, F v⟫_ℂ = ∫ x, (χ v x : ℂ) * conj (g x) ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hF v,hi.coeFn_toLp] with x h₁ h₂
    rw [RCLike.inner_apply,h₁,h₂]
  rw [norm_inner_symm,eq]

omit [MeasurableAdd K] [μ.IsAddLeftInvariant] [AddCommGroup K] [AddCommGroup M] in
theorem pair_int {u : M} (hf : Measurable (fun x => (χ u x : ℂ)))
    {g : K → ℂ} (bg : BM g) : Integrable (fun x => (χ u x : ℂ) * conj (g x)) μ := by
  obtain ⟨mg,B,hB,hb⟩ := bg
  refine BM.int ⟨hf.mul (Complex.continuous_conj.measurable.comp mg),B,hB,fun x => ?_⟩
  rw [norm_mul,Circle.norm_coe,one_mul,RCLike.norm_conj]
  exact hb _

variable {U : Equiv.Perm K} {L : K ≃+ K} {b : K} {a : G}

theorem moving_orthogonal (value : ∀ m x y, χ m (x+y) = χ m x * χ m y)
    (label : ∀ m n x, χ (m+n) x = χ m x * χ n x)
    (sep : ∀ m, m ≠ 0 → ∃ x, χ m x ≠ 1)
    (aff : ∀ x, U x = b + L x) (dual : ∀ v y, χ v (L y) = χ (a • v) y)
    (hu : Pres μ U) (hf : ∀ v, Measurable (fun x => (χ v x : ℂ)))
    (u : M) (inf : (Set.range fun n : ℤ => (a ^ n) • u).Infinite)
    {g : K → ℂ} (hg : Poly μ U g) :
    (∫ x, (χ u x : ℂ) * conj (g x) ∂μ) = 0 := by
  induction hg with
  | add hg hk ih ik =>
    simp only [Pi.add_apply,map_add,mul_add]
    rw [integral_add (pair_int (χ := χ) (hf u) hg.bm) (pair_int (χ := χ) (hf u) hk.bm),
      ih,ik,add_zero]
  | @atom g hg =>
    obtain ⟨bg,z,hz⟩ := hg
    let A := fun v => ∫ x, (χ v x : ℂ) * conj (g x) ∂μ
    have orbit (n : ℤ) : ‖A u‖ = ‖A ((a ^ n) • u)‖ := by
      let e : K ≃ᵐ K := ⟨U ^ n,(hu n).measurable, by
        change Measurable ⇑(U ^ n)⁻¹
        rw [← zpow_neg]
        exact (hu _).measurable⟩
      have hA : A u = ((χ u ((U ^ n) 0) : ℂ) * conj ((z:ℂ)^n)) * A ((a ^ n) • u) := by
        unfold A
        rw [← (hu n).integral_comp e.measurableEmbedding,← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [hz n] with x hx
        rw [affine_pullback value aff dual,hx,map_mul]
        ring
      rw [hA,norm_mul,norm_mul,Circle.norm_coe,RCLike.norm_conj,norm_zpow,
        Circle.norm_coe,one_zpow,one_mul,one_mul]
    change A u = 0
    by_contra hn
    have ht : Tendsto (fun v => ‖A v‖ ^ 2) cofinite (𝓝 0) :=
      (paired_bessel (μ := μ) value label sep hf bg).tendsto_cofinite_zero
    have hp : 0 < ‖A u‖ ^ 2 := pow_pos (norm_pos_iff.mpr hn) _
    have hfin := eventually_cofinite.mp (ht.eventually (gt_mem_nhds hp))
    apply inf
    refine hfin.subset ?_
    rintro _ ⟨n,rfl⟩
    exact not_lt.mpr (by rw [orbit n])

theorem moving_projection (value : ∀ m x y, χ m (x+y) = χ m x * χ m y)
    (label : ∀ m n x, χ (m+n) x = χ m x * χ n x)
    (sep : ∀ m, m ≠ 0 → ∃ x, χ m x ≠ 1)
    (aff : ∀ x, U x = b + L x) (dual : ∀ v y, χ v (L y) = χ (a • v) y)
    (hu : Pres μ U) (hf : ∀ v, Measurable (fun x => (χ v x : ℂ)))
    (u : M) (inf : (Set.range fun n : ℤ => (a ^ n) • u).Infinite) :
    μ[fun x => (χ u x : ℂ)|pureField μ U] =ᵐ[μ] fun _ => (0:ℂ) := by
  have bf : BM (fun x => (χ u x : ℂ)) := ⟨hf u,1,zero_le_one,fun x => (Circle.norm_coe _).le⟩
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (pureField_le μ U) bf.int
    (fun _ _ _ => (integrable_const _).integrableOn) ?_ stronglyMeasurable_const.aestronglyMeasurable
  intro s hs _
  have hm := pureField_le μ U s hs
  let g := s.indicator (fun _ => (1:ℂ))
  have bg : BM g := by
    refine ⟨measurable_const.indicator hm,1,zero_le_one,fun x => ?_⟩
    by_cases h : x ∈ s <;> simp [g,h]
  have pg := pure_approx hu (measurable_const.indicator hs) bg
  rw [integral_zero,← integral_indicator hm]
  symm
  by_contra hn
  obtain ⟨w,hw,h⟩ := pg.2 _ (norm_pos_iff.mpr hn)
  have z := moving_orthogonal value label sep aff dual hu hf u inf hw
  have e : s.indicator (fun x => (χ u x : ℂ)) = fun x => (χ u x : ℂ) * conj (g x) := by
    funext x
    by_cases hx : x ∈ s <;> simp [hx,g]
  rw [e] at h
  have le : ‖∫ x, (χ u x : ℂ) * conj (g x) ∂μ‖ ≤ ∫ x, ‖g x - w x‖ ∂μ := by
    rw [← sub_zero (∫ x, (χ u x : ℂ) * conj (g x) ∂μ),← z,← integral_sub
      (pair_int (χ := χ) (hf u) bg) (pair_int (χ := χ) (hf u) hw.bm)]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    simp only [← mul_sub,← map_sub,norm_mul,Circle.norm_coe,one_mul,RCLike.norm_conj]
  exact (not_lt_of_ge le) h

end Dynamics.JointRotation.Affine
