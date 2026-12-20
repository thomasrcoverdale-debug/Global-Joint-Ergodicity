import Dynamics.JRotationBM
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.MeanErgodic
import Mathlib.Dynamics.Ergodic.Function
open Filter MeasureTheory Topology
open scoped BigOperators ComplexConjugate InnerProductSpace
noncomputable section
namespace Dynamics.JointRotation
variable {X : Type} [MeasurableSpace X]

/-- Scalar mean ergodic theorem for square-integrable observables, with one
centred factor. The transformation can be noninvertible. -/
theorem ergodic_mean_inner (μ : Measure X) {U : X → X} (he : Ergodic U μ)
    {f g : X → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hz : (∫ x, g x ∂μ) = 0) :
    Tendsto (fun N : ℕ => ((N:ℂ)⁻¹) * ∑ n ∈ Finset.range N,
      ∫ x, f (U^[n] x) * conj (g x) ∂μ) atTop (𝓝 0) := by
  let F := hf.toLp f
  let G := hg.toLp g
  let T : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ :=
    Lp.compMeasurePreservingₗᵢ ℂ U he.toMeasurePreserving
  let A := T.toContinuousLinearMap
  have happ (v : Lp ℂ 2 μ) : A v =ᵐ[μ] v ∘ U :=
    Lp.coeFn_compMeasurePreserving v he.toMeasurePreserving
  have hiter (n : ℕ) : A^[n] F =ᵐ[μ] f ∘ U^[n] := by
    induction n with
    | zero => exact hf.coeFn_toLp
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ U]
      exact (happ _).trans (ih.comp_tendsto he.toMeasurePreserving.quasiMeasurePreserving.tendsto_ae)
  have hpair (v : Lp ℂ 2 μ) (w : X → ℂ) (h : v =ᵐ[μ] w) :
      ⟪G,v⟫_ℂ = ∫ x, w x * conj (g x) ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp,h] with x hx hy
    change ⟪hg.toLp g x,v x⟫_ℂ = _
    rw [RCLike.inner_apply,hx,hy]
  let P := (LinearMap.eqLocus A 1).orthogonalProjection F
  have hfix : A P = P := P.property
  have hcomp : (P : Lp ℂ 2 μ) ∘ U =ᵐ[μ] (P : Lp ℂ 2 μ) := by
    have h := happ P
    rw [hfix] at h
    exact h.symm
  obtain ⟨c,hc⟩ := he.ae_eq_const_of_ae_eq_comp_ae (Lp.aestronglyMeasurable _) hcomp
  have hzero : ⟪G,(P : Lp ℂ 2 μ)⟫_ℂ = 0 := by
    rw [hpair _ _ hc]
    change (∫ x, c * conj (g x) ∂μ) = 0
    rw [integral_const_mul,integral_conj,hz,map_zero,mul_zero]
  have hav := A.tendsto_birkhoffAverage_orthogonalProjection T.norm_toContinuousLinearMap_le F
  have h := (tendsto_const_nhds (x := G)).inner (𝕜 := ℂ) hav
  rw [hzero] at h
  refine h.congr' (Eventually.of_forall fun N => ?_)
  simp only [birkhoffAverage,birkhoffSum,id_eq,inner_smul_right,inner_sum]
  apply congrArg ((N:ℂ)⁻¹ * ·)
  exact Finset.sum_congr rfl fun n _ => hpair _ _ (hiter n)

/-- Mean-zero autocorrelations have vanishing Cesàro mean. -/
theorem ergodic_mean (μ : Measure X) [IsProbabilityMeasure μ] {U : Equiv.Perm X}
    (he : Ergodic U μ) (_hi : Measurable ⇑U⁻¹) {f : X → ℂ}
    (hf : BM f) (hz : (∫ x, f x ∂μ) = 0) :
    Tendsto (fun N : ℕ => ((N:ℂ)⁻¹) * ∑ n ∈ Finset.range N,
      ∫ x, f ((U ^ n) x) * conj (f x) ∂μ) atTop (𝓝 0) := by
  obtain ⟨hm,C,_,hb⟩ := hf
  have h : MemLp f 2 μ := MemLp.of_bound hm.aestronglyMeasurable C (ae_of_all μ hb)
  simpa only [Equiv.Perm.coe_pow] using ergodic_mean_inner μ he h h hz

end Dynamics.JointRotation
