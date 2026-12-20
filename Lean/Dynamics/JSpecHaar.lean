import Dynamics.JSpecBase
open Filter MeasureTheory Topology
open scoped BigOperators ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation
variable {ι X A : Type} [Fintype ι]

local instance measJSpecHaar : MeasurableSpace Circle := borel Circle
local instance borelJSpecHaar : BorelSpace Circle := ⟨rfl⟩

theorem select_phase {n : ℤ} (h : n ≠ 0) : ∃ z : Circle, (z:ℂ) ^ n ≠ 1 := by
  let u := Real.pi / (n:ℝ)
  refine ⟨Circle.exp u,?_⟩
  have eq : Circle.exp (n • u) = (Circle.exp u)^n :=
    Circle.expHom.map_zsmul u n
  have he : n • u = Real.pi := by
    rw [zsmul_eq_mul]
    exact mul_div_cancel₀ _ (by exact_mod_cast h : (n:ℝ) ≠ 0)
  rw [← coe_pow,← eq,he]
  exact fun x => Circle.exp_pi_ne_one (Circle.coe_eq_one.mp x)

theorem plane_haar (μ : Measure Bi) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] (m : ZZ) :
    (∫ θ, plane θ m ∂μ) = if m = 0 then 1 else 0 := by
  split
  · subst m; simp [plane]
  next hn =>
    have ex : ∃ z : Bi, plane z m ≠ 1 := by
      by_cases h : m.1 = 0
      · obtain ⟨z,hz⟩ := select_phase (show m.2 ≠ 0 from fun e => hn (Prod.ext h e))
        exact ⟨(1,z),by simpa [plane]⟩
      · obtain ⟨z,hz⟩ := select_phase h
        exact ⟨(z,1),by simpa [plane]⟩
    obtain ⟨z,hz⟩ := ex
    have mul (v : Bi) : plane (z*v) m = plane z m * plane v m := by
      simp only [plane,Prod.fst_mul,Prod.snd_mul,Circle.coe_mul,mul_zpow]
      ring
    have h := integral_mul_left_eq_self (μ := μ) (fun v => plane v m) z
    simp only [mul,integral_const_mul] at h
    by_contra hne
    exact hz (mul_right_cancel₀ hne (h.trans (one_mul _).symm))

end Dynamics.JointRotation
