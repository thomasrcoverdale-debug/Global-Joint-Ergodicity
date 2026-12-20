import Dynamics.EightWeakBlocks
import Dynamics.JRotationBM
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-! # Scalar tests and nonconvergence for logarithmic times

For a triple correlation supported exactly on the powers of two, extracting
complete dyadic blocks rules out every possible scalar limit. -/
open MeasureTheory Filter Topology Finset
open scoped Classical
noncomputable section
namespace Dynamics.ThreeDot
open Dynamics.JointRotation
set_option maxHeartbeats 700000

theorem time_tends : Tendsto (fun n : ℕ => Nat.log 2 (n+1)) atTop atTop := by
  apply tendsto_atTop.2
  intro a
  filter_upwards [eventually_ge_atTop (2^a)] with n hn
  exact Nat.le_log_of_pow_le one_lt_two (by omega)

theorem logAvg_limit {f : ℕ → ℂ} {x : ℂ} :
    Tendsto (logAvg f) atTop (𝓝 x) ↔ Tendsto f atTop (𝓝 x) := by
  refine ⟨logAvg_extract,fun h => ?_⟩
  apply (h.comp time_tends).cesaro_smul.congr'
  filter_upwards with n
  simp only [logAvg,Function.comp_apply,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast]

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {U V : Equiv.Perm X}

theorem Mixing.weak (h : Mixing μ U) : WeakErgodic μ U :=
  fun f g hf hg => logAvg_limit.mpr (h f g hf hg)

/-- Scalar form of weak joint convergence. Arbitrary square-integrable
tests absorb complex conjugation. -/
def WeakJoint (μ : Measure X) (U V : Equiv.Perm X) : Prop :=
  ∀ f g : X → ℂ, BM f → BM g → ∀ h : X → ℂ, MemLp h 2 μ →
    Tendsto (logAvg fun k => ∫ x, h x * f ((U^k) x) * g ((V^k) x) ∂μ)
      atTop (𝓝 ((∫ x, h x ∂μ) * (∫ x, f x ∂μ) * (∫ x, g x ∂μ)))

theorem gap {j : ℕ} (hj : 1 ≤ j) : ¬ ∃ i : ℕ, 2^j + 1 = 2^i := by
  rintro ⟨i,hi⟩
  have hji : j < i := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt hji)
  have hh := Nat.pow_le_pow_right (by decide : 0 < 2) hj
  rw [pow_succ] at h
  omega

theorem oscillates {f : ℕ → ℂ} (hf : ∀ k, f k = if (∃ j : ℕ, k=2^j) then 1 else 0)
    (x : ℂ) : ¬ Tendsto (logAvg f) atTop (𝓝 x) := by
  intro lim
  have h := logAvg_extract lim
  have hp := Nat.tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < 2)
  have hit : Tendsto (fun j : ℕ => f (2^j)) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards with j
    rw [hf,if_pos ⟨j,rfl⟩]
  have miss : Tendsto (fun j : ℕ => f (2^j+1)) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 1] with j hj
    rw [hf,if_neg (gap hj)]
  have e := tendsto_nhds_unique hit (h.comp hp)
  have d := tendsto_nhds_unique miss (h.comp ((tendsto_add_atTop_nat 1).comp hp))
  exact one_ne_zero (e.trans d.symm)

theorem not_weakJoint [IsProbabilityMeasure μ] {f : X → ℂ} (hf : BM f)
    (hc : ∀ k : ℕ, (∫ x, f x * f ((U^k) x) * f ((V^k) x) ∂μ) =
      if (∃ j : ℕ, k=2^j) then 1 else 0) : ¬ WeakJoint μ U V := by
  intro h
  have hm : MemLp f 2 μ := by
    obtain ⟨mf,C,_,b⟩ := hf
    exact MemLp.of_bound mf.aestronglyMeasurable C (ae_of_all _ b)
  exact oscillates hc _ (h f f hf hf f hm)

end Dynamics.ThreeDot
