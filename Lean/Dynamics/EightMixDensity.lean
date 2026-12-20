import Dynamics.EightMixBounds

/-! # Extend two-point mixing on a dense character algebra to L² -/
open MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace Dynamics.ThreeDot.Mixing
open JointRotation.Diagonal.Coding
set_option maxHeartbeats 1200000

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  [μ.WeaklyRegular] {U : Equiv.Perm X}

theorem approx (A : StarSubalgebra ℂ C(X,ℂ)) (sep : A.SeparatesPoints)
    {f : X → ℂ} (hf : MemLp f 2 μ) (C : ℝ) (hc : 0 ≤ C) {ε : ℝ} (he : 0 < ε) :
    ∃ u ∈ A, MemLp (⇑u) 2 μ ∧ size μ (f-⇑u) * C < ε := by
  have p : 0 < ε / (C+1) := by positivity
  obtain ⟨u,hu,small⟩ := algebra_dense A sep hf _ (pow_pos p 2)
  refine ⟨u,hu,MemLp.of_bound u.continuous.aestronglyMeasurable ‖u‖
    (ae_of_all _ (fun x => u.norm_coe_le_norm x)),?_⟩
  have lt : size μ (f-⇑u) < ε / (C+1) := Real.sqrt_lt' p |>.mpr small
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
    (Real.sqrt_nonneg _)) ((lt_div_iff₀ (by positivity : 0 < C+1)).mp lt)

theorem of_algebra (mp : MeasurePreserving U μ μ) (A : StarSubalgebra ℂ C(X,ℂ))
    (sep : A.SeparatesPoints)
    (h : ∀ f g : C(X,ℂ), f ∈ A → g ∈ A → Tendsto (fun k : ℕ => ∫ x, f ((U^k) x) * g x ∂μ)
      atTop (𝓝 ((∫ x, f x ∂μ) * (∫ x, g x ∂μ)))) : Mixing μ U := by
  intro f g hf hg
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have p : 0 < ε/3 := by positivity
  obtain ⟨u,hu,hU,eu⟩ := approx A sep hf (2*size μ g) (by unfold size; positivity) p
  obtain ⟨v,hv,hV,ev⟩ := approx A sep hg (2*size μ u) (by unfold size; positivity) p
  filter_upwards [Metric.tendsto_nhds.mp (h u v hu hv) _ p] with k hk
  have pres : MeasurePreserving ⇑(U^k) μ μ := by rw [Equiv.Perm.coe_pow]; exact mp.iterate _
  have a := (bound pres (hf.sub hU) hg).trans_lt eu
  have b := bound pres hU (hg.sub hV)
  rw [show size μ u * (2*size μ (g-⇑v)) = size μ (g-⇑v) * (2*size μ u) by ring] at b
  rw [← sub_first pres hf hg hU] at a
  rw [← sub_second pres hU hg hV] at b
  have c : ‖error μ ⇑(U^k) u v‖ < ε / 3 := by rw [dist_eq_norm] at hk; exact hk
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _)]
  change ‖error μ ⇑(U^k) f g‖ < ε
  have e1 := norm_sub_le_norm_sub_add_norm_sub
    (error μ ⇑(U^k) f g) (error μ ⇑(U^k) u g) (error μ ⇑(U^k) u v)
  have e2 := norm_sub_le_norm_sub_add_norm_sub (error μ ⇑(U^k) f g) (error μ ⇑(U^k) u v) 0
  rw [sub_zero,sub_zero] at e2
  linarith only [a,b,ev,c,e1,e2]

end Dynamics.ThreeDot.Mixing
