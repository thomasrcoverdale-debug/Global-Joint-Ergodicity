import Mixed.Mean
import Mixed.Defs

/-! # Reduction to unit-bounded observables with zero invariant conditional mean

Clipping gives a pointwise bounded invariant representative. The error from
the invariant term is controlled by the ordinary mean ergodic theorem.
-/

open MeasureTheory MeasurableSpace Filter Topology Finset
noncomputable section
namespace Mixed
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {T S : X → X} {d : ℕ → ℕ}

private lemma integrable_bounded {f : X → ℝ} (hf : Measurable f)
    {C : ℝ} (bf : ∀ x, |f x| ≤ C) : Integrable f μ :=
  memLp_one_iff_integrable.mp (MemLp.of_bound hf.aestronglyMeasurable C
    (ae_of_all μ fun x => by rw [Real.norm_eq_abs]; exact bf x))

private lemma split_centered (μ : Measure X) [IsProbabilityMeasure μ] (S : X → X)
    (g : X → ℝ) (mg : Measurable g) {C : ℝ} (hc : 0 < C) (bg : ∀ x, |g x| ≤ C) :
    ∃ h : X → ℝ, Measurable h ∧ (∀ x, |h x| ≤ 1) ∧ μ[h|invariants S] =ᵐ[μ] 0 ∧
      ∀ᵐ x ∂μ, |μ[g|invariants S] x| ≤ C ∧
        ∀ k : ℕ, g (S^[k] x) = (C+C) * h (S^[k] x) + μ[g|invariants S] x := by
  let r (x : X) := max (-C) (min C (μ[g|invariants S] x))
  have mr : Measurable[invariants S] r :=
    measurable_const.max (measurable_const.min stronglyMeasurable_condExp.measurable)
  have mr' := mr.mono (invariants_le S) le_rfl
  have br (x : X) : |r x| ≤ C := abs_le.mpr
    ⟨le_max_left _ _, max_le (neg_le_self hc.le) (min_le_left _ _)⟩
  have ig : Integrable g μ := integrable_bounded mg bg
  have ir : Integrable r μ := integrable_bounded mr' br
  have er : r =ᵐ[μ] μ[g|invariants S] := by
    have lo := condExp_mono (m := invariants S) (integrable_const (-C)) ig
      (ae_of_all μ fun x => (abs_le.mp (bg x)).1)
    have hi := condExp_mono (m := invariants S) ig (integrable_const C)
      (ae_of_all μ fun x => (abs_le.mp (bg x)).2)
    rw [condExp_const (invariants_le S)] at lo hi
    filter_upwards [lo, hi] with x a b
    exact (congrArg (max (-C)) (min_eq_right b)).trans (max_eq_right a)
  have hr (x : X) (k : ℕ) : r (S^[k] x) = r x := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      refine Eq.trans ?_ ih
      unfold r
      rw [condExp_fixed]
  let h : X → ℝ := (C+C)⁻¹ • (g-r)
  have hp : 0 < C+C := add_pos hc hc
  refine ⟨h, measurable_const.mul (mg.sub mr'), ?_, ?_, ?_⟩
  · intro x
    change |(C+C)⁻¹ * (g x - r x)| ≤ 1
    rw [abs_mul, abs_inv, abs_of_pos hp, inv_mul_le_iff₀ hp, mul_one]
    exact (abs_sub _ _).trans (add_le_add (bg x) (br x))
  · have sub := condExp_sub ig ir (invariants S)
    rw [condExp_of_stronglyMeasurable (invariants_le S) mr.stronglyMeasurable ir] at sub
    filter_upwards [condExp_smul (μ := μ) (C+C)⁻¹ (g-r) (invariants S), sub, er] with x e a b
    exact e.trans (by simp only [Pi.smul_apply, a, Pi.sub_apply, b, sub_self, smul_zero,
      Pi.zero_apply])
  · filter_upwards [er] with x e
    rw [← e]
    refine ⟨br x, fun k => ?_⟩
    change _ = (C+C) * ((C+C)⁻¹ * (_ - r (S^[k] x))) + r x
    rw [hr, mul_inv_cancel_left₀ hp.ne', sub_add_cancel]

theorem indFinal (ht : MeasurePreserving T μ μ) (hs : MeasurePreserving S μ μ)
    (centered : ∀ A : Set X, MeasurableSet A → ∀ h : X → ℝ, Measurable h →
      (∀ x, |h x| ≤ 1) → μ[h|invariants S] =ᵐ[μ] 0 →
      Tendsto (fun N : ℕ => ∫ x, |(∑ n ∈ range N,
        A.indicator (fun _ => (1:ℝ)) (T^[n+1] x) * h (S^[d (n+1)] x)) / (N:ℝ)| ∂μ)
        atTop (𝓝 0)) : IndLimit μ T S d := by
  intro A ma g mg b
  obtain ⟨B, bg⟩ := b
  let C := |B| + 1
  have hc : 0 < C := by unfold C; positivity
  obtain ⟨h, mh, bh, eh, he⟩ := split_centered μ S g mg hc
    (fun x => (bg x).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)))
  let f := A.indicator (fun _ => (1:ℝ))
  have mf : Measurable f := measurable_const.indicator ma
  have bf (x : X) : |f x| ≤ 1 := by
    by_cases hx : x ∈ A <;> simp [f, hx]
  have lim := ((centered A ma h mh bh eh).const_mul (C+C)).add
    ((meanL1 ht f mf ⟨1, bf⟩).const_mul C)
  rw [mul_zero, mul_zero, add_zero] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
    (fun _ => integral_nonneg fun _ => abs_nonneg _) ?_
  intro N
  let F (n : ℕ) (x : X) := f (T^[n+1] x)
  let H (n : ℕ) (x : X) := h (S^[d (n+1)] x)
  have iF (n : ℕ) : Integrable (F n) μ :=
    integrable_bounded (mf.comp (ht.iterate _).measurable) (fun _ => bf _)
  have iFH (n : ℕ) : Integrable (fun x => F n x * H n x) μ :=
    integrable_bounded ((mf.comp (ht.iterate _).measurable).mul
      (mh.comp (hs.iterate _).measurable)) (C := 1) (fun x => by
        rw [abs_mul]
        exact mul_le_one₀ (bf _) (abs_nonneg _) (bh _))
  have i₁ := (((integrable_finset_sum (range N) (fun n _ => iFH n)).div_const
    (N : ℝ)).abs.const_mul (C+C))
  have i₂ := ((((integrable_finset_sum (range N) (fun n _ => iF n)).div_const
    (N : ℝ)).sub (integrable_condExp (μ := μ) (m := invariants T) (f := f))).abs.const_mul C)
  refine le_trans (integral_mono_of_nonneg (ae_of_all μ fun _ => abs_nonneg _) (i₁.add i₂) ?_) ?_
  swap
  · exact le_of_eq ((integral_add i₁ i₂).trans (congrArg₂ (· + ·)
      (integral_const_mul _ _) (integral_const_mul _ _)))
  filter_upwards [he] with x hx
  let e := μ[g|invariants S] x
  let a := μ[f|invariants T] x
  have heq : (∑ n ∈ range N, F n x * g (S^[d (n+1)] x)) / (N:ℝ) - a * e =
      (C+C) * ((∑ n ∈ range N, F n x * H n x) / (N:ℝ)) +
      ((∑ n ∈ range N, F n x) / (N:ℝ) - a) * e := by
    have hsum : (∑ n ∈ range N, F n x * g (S^[d (n+1)] x)) =
        (C+C) * (∑ n ∈ range N, F n x * H n x) + (∑ n ∈ range N, F n x) * e := by
      rw [mul_sum, sum_mul, ← sum_add_distrib]
      refine sum_congr rfl fun n _ => ?_
      rw [hx.2]
      unfold H e
      ring
    rw [hsum]
    ring
  refine le_trans (le_of_eq (congrArg abs heq)) ((abs_add_le _ _).trans ?_)
  rw [abs_mul, abs_of_pos (add_pos hc hc), abs_mul, mul_comm _ |e|]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hx.1 (abs_nonneg _))

end Mixed
