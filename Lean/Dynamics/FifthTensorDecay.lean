import Dynamics.FifthMaximalDisjoint
import Dynamics.JoinProduct

/-! # Dispersed tensors on proper marginals

For a tensor of tests, replacing every entry by its projection to a
pure point factor costs a term with decaying scalar correlations.
This uses the product law on this block only. -/
noncomputable section
open MeasureTheory Filter Topology Finset
open scoped Classical
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Relative
variable {I Ω K : Type} [Fintype I] [MeasurableSpace Ω] [MeasurableSpace K]
  {μ : Measure Ω} {m : Measure K} {p : Ω → I → K} {T : ℕ → Ω → Ω} {S : ℕ → K → K}

omit [Fintype I] in
theorem Decays.products (s : Finset I) {a b : I → ℕ → ℝ}
    (ba : ∀ i n, ‖a i n‖ ≤ 1) (bb : ∀ i n, ‖b i n‖ ≤ 1)
    (e : ∀ i, Decays (fun n => a i n - b i n)) :
    Decays (fun n => (∏ i ∈ s, a i n) - ∏ i ∈ s, b i n) := by
  induction s using Finset.induction_on with
  | empty => simpa using Decays.zero
  | @insert i s h ih =>
    have cut {d c : ℕ → ℝ} (hd : Decays d) (hc : ∀ n, ‖c n‖ ≤ 1) :
        Decays (fun n => d n * c n) := by
      refine hd.mono fun n => ?_
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hc n)
    have bnd (n : ℕ) : ‖∏ j ∈ s, a j n‖ ≤ 1 := by
      rw [norm_prod]
      exact prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => ba _ _
    have r := (cut (e i) bnd).add (cut ih (bb i))
    refine r.mono fun n => ?_
    rw [prod_insert h,prod_insert h]
    exact (congrArg abs (by ring : a i n * (∏ j ∈ s, a j n) - b i n * (∏ j ∈ s, b j n) =
      (a i n - b i n) * (∏ j ∈ s, a j n) +
        ((∏ j ∈ s, a j n) - ∏ j ∈ s, b j n) * b i n)).le

def tensorR (f : I → K → ℝ) (x : I → K) : ℝ := ∏ i, f i (x i)

theorem tensorR.meas {f : I → K → ℝ} (mf : ∀ i, Measurable (f i)) :
    Measurable (tensorR f) :=
  univ.measurable_prod fun i _ => (mf i).comp (measurable_pi_apply i)

omit [MeasurableSpace K] in
theorem tensorR.bd {f : I → K → ℝ} (bf : ∀ i x, ‖f i x‖ ≤ 1) (x : I → K) :
    ‖tensorR f x‖ ≤ 1 := by
  rw [tensorR,norm_prod]
  exact prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => bf _ _

omit [MeasurableSpace K] in
theorem tensorR.box (A : I → Set K) :
    (Set.pi Set.univ A).indicator (fun _ => (1:ℝ)) =
      tensorR (fun i => (A i).indicator (fun _ => (1:ℝ))) := by
  funext y
  by_cases hy : y ∈ Set.pi Set.univ A
  · rw [Set.indicator_of_mem hy]
    exact (prod_eq_one fun i _ => Set.indicator_of_mem (hy i (Set.mem_univ _)) _).symm
  rw [Set.indicator_of_not_mem hy]
  have he : ¬ ∀ i, y i ∈ A i := fun h' => hy (fun i _ => h' i)
  obtain ⟨i,hi⟩ := not_forall.mp he
  exact (prod_eq_zero (mem_univ i) (Set.indicator_of_not_mem hi _)).symm

variable [IsProbabilityMeasure m] [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem tensorR.integral (hp : MeasurePreserving p μ (Measure.pi (fun _ => m)))
    {f : I → K → ℝ} (mf : ∀ i, Measurable (f i)) :
    (∫ x, tensorR f (p x) ∂μ) = ∏ i, ∫ y, f i y ∂m := by
  rw [← integral_map hp.measurable.aemeasurable (tensorR.meas mf).aestronglyMeasurable,hp.map_eq]
  exact @integral_fintype_prod_eq_prod ℝ _ I _ (fun _ => K) f
    (fun _ => ⟨m⟩) (fun _ => show SigmaFinite m from inferInstance)

omit [IsProbabilityMeasure μ] in
theorem tensorR.mixed (hp : MeasurePreserving p μ (Measure.pi (fun _ => m)))
    (ms : ∀ n, Measurable (S n)) (eq : ∀ n x i, p (T n x) i = S n (p x i))
    {f g h : I → K → ℝ}
    (mf : ∀ i, Measurable (f i)) (bf : ∀ i x, ‖f i x‖ ≤ 1)
    (mg : ∀ i, Measurable (g i)) (bg : ∀ i x, ‖g i x‖ ≤ 1)
    (mh : ∀ i, Measurable (h i)) (bh : ∀ i x, ‖h i x‖ ≤ 1)
    (mix : ∀ i, Decays (fun n => ∫ x, (f i - g i) (S n x) * h i x ∂m)) :
    Decays (fun n => (∫ x, tensorR f (p (T n x)) * tensorR h (p x) ∂μ) -
      ∫ x, tensorR g (p (T n x)) * tensorR h (p x) ∂μ) := by
  let A (w : I → K → ℝ) (i : I) (n : ℕ) (x : K) := w i (S n x) * h i x
  have bd (w : I → K → ℝ) (bw : ∀ i x, ‖w i x‖ ≤ 1) (i n x) : ‖A w i n x‖ ≤ 1 :=
    (norm_mul_le _ _).trans (mul_le_one₀ (bw _ _) (norm_nonneg _) (bh _ _))
  have b (w : I → K → ℝ) (bw : ∀ i x, ‖w i x‖ ≤ 1) (i n) :
      ‖∫ x, A w i n x ∂m‖ ≤ 1 := by
    simpa using norm_integral_le_of_norm_le_const (μ := m) (ae_of_all _ (bd w bw i n))
  have a (w : I → K → ℝ) (mw : ∀ i, Measurable (w i)) (i n) :
      Measurable (A w i n) := ((mw i).comp (ms n)).mul (mh i)
  have d (w : I → K → ℝ) (mw : ∀ i, Measurable (w i)) (n) :
      (∫ x, tensorR w (p (T n x)) * tensorR h (p x) ∂μ) =
      ∏ i, ∫ x, A w i n x ∂m := by
    refine Eq.trans ?_ (tensorR.integral hp (fun i => a w mw i n))
    simp only [tensorR,← prod_mul_distrib,eq,A]
  simp_rw [d f mf,d g mg]
  apply Decays.products univ (b f bf) (b g bg)
  intro i
  apply (mix i).mono
  intro n
  have ia (w : I → K → ℝ) (mw : ∀ i, Measurable (w i)) (bw : ∀ i x, ‖w i x‖ ≤ 1) :
      Integrable (A w i n) m :=
    (integrable_const _).mono' (a w mw i n).aestronglyMeasurable (ae_of_all _ (bd w bw i n))
  simp only [← integral_sub (ia f mf bf) (ia g mg bg), Pi.sub_apply,sub_mul,A]
  exact le_rfl

end Dynamics.JointRotation.Join.Saturation.Inverse.Relative

