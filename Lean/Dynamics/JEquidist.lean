import Dynamics.JCompact
open Filter MeasureTheory Topology
open scoped BigOperators ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation
variable {ι X A : Type} [Fintype ι]

variable {K : Type} [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] {ρ : ℕ → Times ι → ℝ}

def walk (a b : ι → K) (p : PairTimes ι) :=
  (∏ i, (a i) ^ (p.1 i)) * (∏ i, (b i) ^ (p.2 i))

omit [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] in
theorem phase_walk (a b : ι → K) (χ : K →* Circle) (m : PairTimes ι) :
    (χ (walk a b m) : ℂ) = paired (χ ∘ a,χ ∘ b) m := by
  unfold paired walk phase
  rw [map_mul,map_prod,map_prod,Circle.coe_mul]
  simp only [map_zpow,Function.comp_apply]
  change Circle.coeHom _ * Circle.coeHom _ = _
  rw [map_prod,map_prod]
  simp only [Circle.coeHom_apply, coe_pow]

omit [CompactSpace K] in
theorem test_tone (h : ∀ n, Law (ρ n)) (hc : Cancels ρ) {a b : ι → K}
    (hd : DenseRange (walk a b)) {f : C(K,ℂ)} (hf : f ∈ tones K) :
    Tendsto (fun n => expect (twice (ρ n)) (fun m => f (walk a b m)))
      atTop (𝓝 (∫ x, f x ∂μ)) := by
  obtain ⟨χ,_,ef⟩ := hf
  have char (m) : f (walk a b m) = paired (χ ∘ a, χ ∘ b) m :=
    (ef _).trans (phase_walk _ _ _ _)
  by_cases hzero : (χ ∘ a,χ ∘ b) = 1
  · have hone : (f : K → ℂ) = fun _ => 1 := by
      apply hd.equalizer f.continuous continuous_const
      funext m
      change f (walk a b m) = 1
      rw [char,hzero]
      exact (show phase (1 : ι → Circle) m.1 * phase (1 : ι → Circle) m.2 = 1 by simp [phase_one])
    simp only [hone,expect,mul_one,← Complex.ofReal_tsum,fun n => (double_prob (q := ρ n) (h n)).2.tsum_eq]
    simp
  obtain ⟨z,hz⟩ : ∃ z, χ z ≠ 1 := by
    refine Classical.byContradiction fun he => hzero ?_
    have hall (x : K) : χ x = 1 := by exact not_not.mp (fun hne => he ⟨x,hne⟩)
    exact Prod.ext (funext fun i => hall (a i)) (funext fun i => hall (b i))
  have ih : (∫ x, f x ∂μ) = 0 := by
    have e := integral_mul_left_eq_self (μ := μ) (fun x => (χ x : ℂ)) z
    simp only [map_mul,Circle.coe_mul,integral_const_mul] at e
    simp_rw [ef]
    refine Classical.byContradiction fun nz => ?_
    exact hz (Circle.coe_eq_one.mp (mul_right_cancel₀ nz (e.trans (one_mul _).symm)))
  rw [ih]
  simp_rw [char]
  exact double_cancellation h hc _ hzero


omit [CommGroup K] [IsTopologicalGroup K] [μ.IsMulLeftInvariant] in
theorem compact_int (g : C(K,ℂ)) : Integrable g μ :=
  (integrable_const ‖g‖).mono' g.continuous.aestronglyMeasurable
    (ae_of_all _ fun x => g.norm_coe_le_norm x)

omit [IsTopologicalGroup K] [MeasurableSpace K] [BorelSpace K] in
theorem eval_sum (h : ∀ n, Law (ρ n)) (a b : ι → K) (n : ℕ) (f : C(K,ℂ)) :
    Summable (fun m => (twice (ρ n) m : ℂ) * f (walk a b m)) :=
  (bounded_sum (double_prob (q := ρ n) (h n)) (f := fun m => f (walk a b m))
    (fun _ => f.norm_coe_le_norm _)).1.of_norm

theorem test_poly (h : ∀ n, Law (ρ n)) (hc : Cancels ρ) {a b : ι → K}
    (hd : DenseRange (walk a b)) {f : C(K,ℂ)} (hf : f ∈ harm K) :
    Tendsto (fun n => expect (twice (ρ n)) (fun m => f (walk a b m)))
      atTop (𝓝 (∫ x, f x ∂μ)) := by
  refine Submodule.span_induction (s := tones K) (p := fun g _ =>
    Tendsto (fun n => expect (twice (ρ n)) (fun m => g (walk a b m)))
      atTop (𝓝 (∫ x, g x ∂μ))) ?_ ?_ ?_ ?_ hf
  · exact fun _ hm => test_tone h hc hd hm
  · simp [expect]
  · intro u v _ _ hu hv
    simp only [ContinuousMap.add_apply,integral_add (compact_int u) (compact_int v)]
    refine (hu.add hv).congr ?_
    intro n
    simp only [expect, mul_add,(eval_sum h a b n u).tsum_add (eval_sum h a b n v)]
  · intro t u _ hu
    simp only [ContinuousMap.smul_apply,smul_eq_mul,integral_const_mul]
    refine (hu.const_mul t).congr ?_
    intro n
    change t * (∑' m, (twice (ρ n) m : ℂ) * u (walk a b m)) = _
    rw [← tsum_mul_left]
    apply tsum_congr
    intro m
    ring


