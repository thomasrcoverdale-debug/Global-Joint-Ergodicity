import Dynamics.NextFactor

/-! Orthogonality descends through a measurable factor. On the factor the
conditional expectation onto the full common eigenfunction field vanishes,
even when only one source transformation intertwines with a factor map. -/
open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace Dynamics.JointRotation.Diagonal

set_option maxHeartbeats 500000
variable {X Y ι : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {T : Equiv.Perm X} {p : X → Y}

/-- An eigenvector of the factor pulls back to an eigenvector upstairs.
The proof uses measure preservation to compare representatives after a shift. -/
theorem OffKronecker.of_comp {S : Equiv.Perm Y} {f : Y → ℂ}
    (h : OffKronecker μ T (f ∘ p)) (ht : Pres μ T) (hp : Measurable p)
    (eq : ∀ x, p (T x) = S (p x)) (hf : Measurable f) :
    OffKronecker (μ.map p) S f := by
  have mp : MeasurePreserving p μ (μ.map p) := ⟨hp,rfl⟩
  have mt : MeasurePreserving T μ μ := by simpa using ht 1
  intro z v hv
  let w := Lp.compMeasurePreserving p mp v
  have hw : ∀ᵐ x ∂μ, w x = v (p x) := Lp.coeFn_compMeasurePreserving v mp
  have ew : ∀ᵐ x ∂μ, w (T x) = (z:ℂ) * w x := by
    filter_upwards [hw,mt.quasiMeasurePreserving.tendsto_ae.eventually hw,
      mp.quasiMeasurePreserving.tendsto_ae.eventually hv] with x hx hy hz
    rw [hy,hx,eq]
    exact hz
  have hm : Measurable (fun y => v y * conj (f y)) :=
    (Lp.stronglyMeasurable v).measurable.mul (Complex.continuous_conj.measurable.comp hf)
  rw [integral_map hp.aemeasurable hm.aestronglyMeasurable]
  refine Eq.trans (integral_congr_ae ?_) (h z w ew)
  filter_upwards [hw] with x hx
  simp only [Function.comp_apply,hx]

variable [IsProbabilityMeasure μ] {g w : X → ℂ}

/-- Unit bounds on the tested function allow L¹ approximation of its
partner. No common bound on the approximating polynomials is used. -/
theorem OffKronecker.pair_approx (h : OffKronecker μ T g)
    (ht : Pres μ T) (hg : Measurable g) (bg : ∀ x, ‖g x‖ ≤ 1) (hw : Approx μ T w) :
    (∫ x, w x * conj (g x) ∂μ) = 0 := by
  have bound (v : X → ℂ) (x : X) : ‖v x * conj (g x)‖ ≤ ‖v x‖ := by
    rw [norm_mul,RCLike.norm_conj]
    exact mul_le_of_le_one_right (norm_nonneg _) (bg x)
  have int {v : X → ℂ} (hv : BM v) : Integrable (fun x => v x * conj (g x)) μ :=
    hv.int.norm.mono' (hv.1.mul (Complex.continuous_conj.measurable.comp hg)).aestronglyMeasurable
      (ae_of_all μ (bound v))
  have poly {v : X → ℂ} (hv : Poly μ T v) : (∫ x, v x * conj (g x) ∂μ) = 0 := by
    induction hv with
    | @atom v hv =>
      obtain ⟨⟨mv,B,_,bv⟩,z,ez⟩ := hv
      have mv2 : MemLp v 2 μ := MemLp.of_bound mv.aestronglyMeasurable B (ae_of_all μ bv)
      let V := mv2.toLp v
      have mt : MeasurePreserving T μ μ := by simpa using ht 1
      have ev : ∀ᵐ x ∂μ, v (T x) = (z:ℂ) * v x := by simpa using ez 1
      have eq : ∀ᵐ x ∂μ, V x = v x := mv2.coeFn_toLp
      have eV : ∀ᵐ x ∂μ, V (T x) = (z:ℂ) * V x := by
        filter_upwards [eq,mt.quasiMeasurePreserving.tendsto_ae.eventually eq,ev] with x hx hy hz
        rw [hy,hx,hz]
      refine Eq.trans (integral_congr_ae ?_) (h z V eV)
      filter_upwards [eq] with x hx
      rw [hx]
    | add a b ha hb =>
      simp only [Pi.add_apply,add_mul]
      rw [integral_add (int a.bm) (int b.bm),ha,hb,add_zero]
  by_contra ne
  obtain ⟨v,hv,lt⟩ := hw.2 _ (norm_pos_iff.mpr ne)
  apply lt_irrefl _ (lt_of_le_of_lt ?_ lt)
  rw [← sub_zero (∫ x, w x * conj (g x) ∂μ),← poly hv,← integral_sub (int hw.1) (int hv.bm)]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    (hw.1.sub hv.bm).int.norm (ae_of_all _ fun x => ?_)
  simpa only [Pi.sub_apply,sub_mul] using bound (w - v) x

theorem OffKronecker.condExp_eq_zero {U : ι → Equiv.Perm X} {i : ι}
    (h : OffKronecker μ (U i) g) (he : ∀ j, Ergodic (U j) μ)
    (hi : ∀ j, Measurable ⇑(U j)⁻¹) (co : ∀ j k, Commute (U j) (U k))
    (hg : Measurable g) (bg : ∀ x, ‖g x‖ ≤ 1) :
    μ[g|eigenField μ U] =ᵐ[μ] 0 := by
  have hpair := h.pair_approx (Pres.of_ergodic (he i) (hi i)) hg bg (project_approx he hi co i g)
  have h2 : MemLp g 2 μ := MemLp.of_bound hg.aestronglyMeasurable 1 (ae_of_all μ bg)
  let F := h2.toLp g
  let P : Lp ℂ 2 μ := condExpL2 ℂ ℂ (eigenField_le μ U) F
  have hp : ⇑P =ᵐ[μ] μ[g|eigenField μ U] :=
    h2.condExpL2_ae_eq_condExp (𝕜 := ℂ) (eigenField_le μ U)
  have mp : AEStronglyMeasurable[eigenField μ U] P μ :=
    stronglyMeasurable_condExp.aestronglyMeasurable.congr hp.symm
  have hz : P = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    refine (inner_condExpL2_eq_inner_fun (𝕜 := ℂ) (eigenField_le μ U) F P mp).trans ?_
    rw [L2.inner_def]
    refine Eq.trans (integral_congr_ae ?_) hpair
    filter_upwards [hp.trans (project_ae U hg bg).symm,h2.coeFn_toLp] with x hx hy
    change F x = g x at hy
    rw [RCLike.inner_apply,hx,hy]
  refine hp.symm.trans ?_
  rw [hz]
  exact Lp.coeFn_zero ℂ 2 μ

/-- A coded observable whose pullback is orthogonal to a single source
Kronecker factor is centered over the common factor of the coded family. -/
theorem OffKronecker.condExp_map_eq_zero {V : ι → Equiv.Perm Y} {f : Y → ℂ}
    (h : OffKronecker μ T (f ∘ p)) (ht : Pres μ T) (hp : Measurable p)
    (i : ι) (eq : ∀ x, p (T x) = V i (p x))
    (he : ∀ j, Ergodic (V j) (μ.map p)) (hi : ∀ j, Measurable ⇑(V j)⁻¹)
    (co : ∀ j k, Commute (V j) (V k)) (hf : Measurable f) (hb : ∀ y, ‖f y‖ ≤ 1) :
    (μ.map p)[f|eigenField (μ.map p) V] =ᵐ[μ.map p] 0 := by
  haveI : IsProbabilityMeasure (μ.map p) := isProbabilityMeasure_map hp.aemeasurable
  exact (h.of_comp ht hp eq hf).condExp_eq_zero he hi co hf hb

end Dynamics.JointRotation.Diagonal
