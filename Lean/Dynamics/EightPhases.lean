import Dynamics.EightSeq

/-! # The all-frequency hypothesis in the two questions

Use positive integer sampling, real frequencies in [0,1), and the
ordinary additive exponential. Endpoints at rational frequencies
are included, even for a tuple of finite-order characters. -/
open Filter Topology Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Sequences
open Dynamics.Kuca

variable {ι : Type} [Fintype ι] (a : ι → ℕ → ℤ)

/-- Equation (5) of Frantzikinakis, also Kuca's Lemma 2.4(i). -/
def AllPhases : Prop :=
  ∀ t : ι → ℝ, (∀ i, t i ∈ Set.Ico 0 1) → t ≠ 0 →
    Tendsto (fun N : ℕ => (∑ n ∈ range N, Complex.exp
      ((↑(∑ i, (a i (n+1) : ℝ) * t i) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I))) / (N : ℂ))
      atTop (𝓝 0)

theorem unit_phase {x : ℝ} (hx : x ∈ Set.Ico 0 1) (e : wave x = 1) : x = 0 := by
  obtain ⟨n,hn⟩ := Complex.exp_eq_one_iff.mp e
  have hπ : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have h : x = n := Complex.ofReal_injective (by push_cast; exact mul_right_cancel₀ hπ hn)
  rw [h] at hx ⊢
  have nn : 0 ≤ n := by exact_mod_cast hx.1
  have nl : n < 1 := by exact_mod_cast hx.2
  simp [show n = 0 by omega]

theorem representative (z : Circle) :
    ∃ t ∈ Set.Ico (0:ℝ) 1, (z : ℂ) = wave t := by
  obtain ⟨x,h⟩ := circle_wave z
  refine ⟨Int.fract x,⟨Int.fract_nonneg _,Int.fract_lt_one _⟩,?_⟩
  rw [h,Int.fract,wave_sub,integer_wave]
  simp

theorem product_phase (z : ι → Circle) (t : ι → ℝ) (h : ∀ i, (z i : ℂ) = wave (t i))
    (n : ℕ) :
    (∏ i, (z i : ℂ) ^ (a i (n+1))) =
      Complex.exp ((↑(∑ i, (a i (n+1) : ℝ) * t i) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) := by
  simp_rw [h,show ∀ i, (a i (n+1) : ℝ) * t i = t i * (a i (n+1) : ℝ) from fun _ => mul_comm _ _]
  exact product_wave t (fun i => a i (n+1))

theorem allPhases_iff : AllPhases a ↔ Fourier a := by
  constructor
  · intro h z hz
    choose t ht he using fun i => representative (z i)
    have nt : t ≠ 0 := by
      intro e
      apply hz
      ext i
      rw [he,e]
      simp [wave]
    simp_rw [product_phase a z t he]
    exact h t ht nt
  · intro h t ht nt
    let z : ι → Circle := fun i => ⟨wave (t i),mem_sphere_zero_iff_norm.mpr (wave_norm _)⟩
    have hz : z ≠ 1 := by
      intro e
      apply nt
      funext i
      exact unit_phase (ht i) (congrArg (fun x : Circle => (x : ℂ)) (congrFun e i))
    have hyp := h z hz
    simp_rw [product_phase a z t (fun _ => rfl)] at hyp
    exact hyp

end Dynamics.JointRotation.Sequences
