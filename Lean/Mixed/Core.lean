import Mixed.Gibbs
import Mixed.Rate
import Mixed.Word

/-! # The entropy argument

Use the stationary word probabilities as weights. The block test only needs
one real observable and scalar convergence of its product integrals. It can
therefore be proved on a separate probability space. -/
open MeasureTheory MeasurableSpace Filter Topology Finset
open scoped Classical
noncomputable section
namespace Mixed
set_option maxHeartbeats 900000
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

private theorem weighted {ι : Type} [Fintype ι] (q : ι → ℝ) (hq : ∑ i, q i = 1)
    (u v : ι → ℕ → ℝ)
    (hu : ∀ i, Tendsto (fun N => (∑ n ∈ range N, u i n) / (N:ℝ)) atTop (𝓝 1))
    (hv : ∀ i, Tendsto (fun N => (∑ n ∈ range N, v i n) / (N:ℝ)) atTop (𝓝 1)) :
    Tendsto (fun N => (∑ n ∈ range N, ∑ i, q i * (u i n + v i n)) / (N:ℝ)) atTop (𝓝 2) := by
  have h := tendsto_finset_sum univ (fun i _ => ((hu i).add (hv i)).const_mul (q i))
  rw [← sum_mul, hq, one_mul, one_add_one_eq_two] at h
  refine h.congr' (Eventually.of_forall fun N => ?_)
  dsimp only
  rw [sum_comm (s := range N), Finset.sum_div]
  apply sum_congr rfl
  intro i _
  rw [← Finset.mul_sum, sum_add_distrib, mul_div_assoc, add_div]

def BlockTest (μ : Measure X) (S : X → X) (d : ℕ → ℕ) (h : X → ℝ) : Prop :=
  ∀ {m : ℕ} (b : Fin m → ℝ),
    Tendsto (fun N : ℕ => (∑ n ∈ range N, ∫ x,
      ∏ j, (1 + b j * h (S^[d (n+1+j.val)] x)) ∂μ) / (N:ℝ)) atTop (𝓝 1)

theorem centered {T S : X → X} {d : ℕ → ℕ} (ht : MeasurePreserving T μ μ)
    (hs : MeasurePreserving S μ μ) (hz : ZeroEntropy μ T)
    (A : Set X) (ma : MeasurableSet A) (h : X → ℝ)
    (mh : Measurable h) (bh : ∀ x, |h x| ≤ 1) (test : BlockTest μ S d h) :
    Tendsto (fun N : ℕ => ∫ x, |(∑ n ∈ range N,
      A.indicator (fun _ => (1:ℝ)) (T^[n+1] x) * h (S^[d (n+1)] x)) / (N:ℝ)| ∂μ)
      atTop (𝓝 0) := by
  let z (n : ℕ) (x : X) := A.indicator (fun _ => (1:ℝ)) (T^[n+1] x) * h (S^[d (n+1)] x)
  have bz (n x) : |z n x| ≤ 1 := by
    by_cases he : T^[n+1] x ∈ A
    · simpa only [z,Set.indicator_of_mem he,one_mul] using bh (S^[d (n+1)] x)
    · simp only [z,Set.indicator_of_not_mem he,zero_mul,abs_zero,zero_le_one]
  have iz (n) : Integrable (z n) μ := by
    have mz : Measurable (z n) :=
      ((measurable_const.indicator ma).comp (ht.iterate (n+1)).measurable).mul
        (mh.comp (hs.iterate _).measurable)
    exact (integrable_const (1:ℝ)).mono' mz.aestronglyMeasurable
      (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using bz n x)
  apply rate z iz bz (fun m => entropy μ (word T A m)) (hz A ma)
  intro t pt st m
  let w := word T A m
  have mw : Measurable w := measWord ht ma m
  let y (n : ℕ) (j : Fin m) (x : X) := h (S^[d (n+1+j.val)] x)
  let L (a : ℝ) (b : Fin m → Bool) (n : ℕ) :=
    ∫ x, ∏ j, (1 + (a * bit (b j)) * y n j x) ∂μ
  refine ⟨_, weighted (mass μ w) (sum_mass mw) (L t) (L (-t))
    (fun b => test (fun j => t * bit (b j))) (fun b => test (fun j => -t * bit (b j))), ?_⟩
  intro n
  have gb := gibbs (μ := μ) (w ∘ T^[n+1]) (mw.comp (ht.iterate _).measurable)
    (y n) (fun _ => mh.comp (hs.iterate _).measurable) (fun _ _ => bh _) t pt st
  have eq (j : Fin m) (x : X) :
      bit ((w ∘ T^[n+1]) x j) * y n j x = z (n+j.val) x := by
    have e₁ : n+j.val+1 = j.val+(n+1) := by omega
    have e₂ : n+1+j.val = j.val+(n+1) := by omega
    dsimp only [z, y]
    rw [e₁, e₂, Function.iterate_add_apply]
    simp [w, bit, word, Set.indicator]
  simp only [eq, entropy, mass_comp mw (ht.iterate (n+1))] at gb
  exact gb

end Mixed
