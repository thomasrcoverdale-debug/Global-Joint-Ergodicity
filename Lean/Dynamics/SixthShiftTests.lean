import Dynamics.SixthLattice
/-! # Translation of finite tests and a bound on the rounded coordinates -/
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation
open Dynamics.Joint.Strip

theorem shift_tests {J : Type} [Fintype J] {c : Coordinates J}
    {R : Set (Grid c)} {C : ℕ} (h : Joint.HasTests R C) (u : Grid c) :
    Joint.HasTests {v : Grid c | v * u ∈ R} C := by
  intro H
  obtain ⟨G,g,f,q,t,sur,sub,b⟩ := h H
  refine ⟨G,g,f,q,t.image (fun x => x * (q u)⁻¹),sur,?_,?_⟩
  · intro v hv
    exact Finset.mem_image.mpr ⟨q (v * u),sub _ hv,by simp⟩
  · exact (Nat.mul_le_mul_left H Finset.card_image_le).trans b

theorem rounded_half_bound {I : Type} [Fintype I] (θ : I → ℝ) (m : ℤ) :
    ‖stripMap θ (rounded θ m)‖ ≤ 1 / 2 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)).mpr
  intro i
  rw [Real.norm_eq_abs]
  change |(m : ℝ) * θ i - (⌊(m:ℝ) * θ i + 1/2⌋ : ℝ)| ≤ 1/2
  have lo := Int.floor_le ((m:ℝ) * θ i + 1/2)
  have hi := Int.lt_floor_add_one ((m:ℝ) * θ i + 1/2)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem rounded_bound {I : Type} [Fintype I] (θ : I → ℝ) (m : ℤ) :
    ‖stripMap θ (rounded θ m)‖ ≤ 1 := (rounded_half_bound θ m).trans (by norm_num)

end Dynamics.JointRotation
