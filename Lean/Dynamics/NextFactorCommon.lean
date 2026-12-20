import Dynamics.JRotationBM
import Mathlib.Dynamics.Ergodic.Function
import Mathlib.MeasureTheory.Function.L2Space

/-! For two commuting maps, an eigenfunction of the ergodic first map is
also an eigenfunction of the second. Normalize a nonzero vector to modulus
one almost everywhere without changing its eigenvalue. -/
open Filter MeasureTheory
noncomputable section
namespace Dynamics.JointRotation.Diagonal

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T S : Equiv.Perm X} {g : X → ℂ} {z : Circle}

omit [IsProbabilityMeasure μ] in
theorem eigen_iterate (ht : Pres μ T) (hv : ∀ᵐ x ∂μ, g (T x) = (z:ℂ) * g x) (n : ℤ) :
    ∀ᵐ x ∂μ, g ((T ^ n) x) = (z:ℂ)^n * g x := by
  induction n using Int.induction_on with
  | hz => simp
  | hp n ih =>
    filter_upwards [ih,(ht (n : ℤ)).quasiMeasurePreserving.tendsto_ae.eventually hv] with x hx hy
    rw [add_comm,zpow_add,zpow_one,Equiv.Perm.mul_apply,hy,hx,zpow_add₀ (Circle.coe_ne_zero z),
      zpow_one,mul_assoc]
  | hn n ih =>
    filter_upwards [ih,(ht (-(n : ℤ)-1)).quasiMeasurePreserving.tendsto_ae.eventually hv] with x hx hy
    change g ((T ^ (1:ℤ) * T ^ (-(n:ℤ)-1)) x) = _ at hy
    rw [← zpow_add,show (1:ℤ) + (-(n:ℤ)-1) = -n by omega] at hy
    apply mul_left_cancel₀ (Circle.coe_ne_zero z)
    have e := zpow_add₀ (Circle.coe_ne_zero z) (1 : ℤ) (-(n:ℤ)-1)
    rw [zpow_one,show (1:ℤ) + (-(n:ℤ)-1) = -n by omega] at e
    rw [← hy,hx,← mul_assoc,← e]

omit [IsProbabilityMeasure μ] in
theorem eigen_modulus (ht : Ergodic T μ) (hg : Measurable g)
    (hv : ∀ᵐ x ∂μ, g (T x) = (z:ℂ) * g x) : ∃ r, ∀ᵐ x ∂μ, ‖g x‖ = r := by
  refine ht.ae_eq_const_of_ae_eq_comp₀ hg.norm.nullMeasurable ?_
  filter_upwards [hv] with x hx
  simp only [Function.comp_apply,hx,norm_mul,Circle.norm_coe,one_mul]

omit [IsProbabilityMeasure μ] in
theorem unit_eigen (ht : Ergodic T μ) (hi : Measurable ⇑T⁻¹) {z : Circle}
    {v : Lp ℂ 2 μ} (hn : v ≠ 0) (hv : ∀ᵐ x ∂μ, v (T x) = (z:ℂ) * v x) :
    ∃ g : X → ℂ, Measurable g ∧ (∀ x, ‖g x‖ ≤ 1) ∧ (∀ᵐ x ∂μ, ‖g x‖ = 1) ∧
      ∀ n : ℤ, ∀ᵐ x ∂μ, g ((T ^ n) x) = (z:ℂ)^n * g x := by
  have hm := (Lp.stronglyMeasurable v).measurable
  obtain ⟨r,hr⟩ := eigen_modulus ht hm hv
  have ne : r ≠ 0 := by
    intro e
    apply hn
    apply Lp.ext
    filter_upwards [Lp.coeFn_zero ℂ 2 μ,hr] with x hx h
    exact (norm_eq_zero.mp (h.trans e)).trans hx.symm
  refine ⟨fun x => v x / ↑‖v x‖,hm.div (g := fun x => Complex.ofReal ‖v x‖) hm.norm.complex_ofReal,fun x => ?_,?_,?_⟩
  · rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
    exact div_le_one_of_le₀ le_rfl (norm_nonneg _)
  · filter_upwards [hr] with x h
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),h,div_self ne]
  · intro n
    have hp := Pres.of_ergodic ht hi
    have iter := eigen_iterate (z := z) (g := ⇑v) hp hv n
    filter_upwards [iter,hr,(hp n).quasiMeasurePreserving.tendsto_ae.eventually hr] with x hx h₁ h₂
    simp only [h₁,h₂]
    rw [hx,mul_div_assoc]

theorem common_eigen (ht : Ergodic T μ) (hs : Pres μ S) (co : Commute S T)
    (hg : Measurable g) (hv : ∀ᵐ x ∂μ, g (T x) = (z:ℂ) * g x) :
    ∃ w : Circle, ∀ n : ℤ, ∀ᵐ x ∂μ, g ((S ^ n) x) = (w:ℂ)^n * g x := by
  have mp : MeasurePreserving S μ μ := by simpa using hs 1
  obtain ⟨r,hr⟩ := eigen_modulus ht hg hv
  have hs' := mp.quasiMeasurePreserving.tendsto_ae.eventually hr
  by_cases hz : r = 0
  · refine ⟨1,eigen_iterate hs ?_⟩
    filter_upwards [hr,hs'] with x hx hy
    rw [norm_eq_zero.mp (hy.trans hz),norm_eq_zero.mp (hx.trans hz),mul_zero]
  let q (x : X) := g (S x) / g x
  have hq : Measurable q := (hg.comp mp.measurable).div hg
  have eq : q ∘ T =ᵐ[μ] q := by
    filter_upwards [hv,mp.quasiMeasurePreserving.tendsto_ae.eventually hv] with x hx hy
    change g (S (T x)) / g (T x) = g (S x) / g x
    rw [show S (T x) = T (S x) from DFunLike.congr_fun co.eq x,hy,hx,
      mul_div_mul_left _ _ (Circle.coe_ne_zero z)]
  obtain ⟨c,hc⟩ := ht.ae_eq_const_of_ae_eq_comp₀ hq.nullMeasurable eq
  have hc' : ‖c‖ = 1 := by
    obtain ⟨x,⟨h,gx⟩,sx⟩ := ((hc.and hr).and hs').exists
    change g (S x) / g x = c at h
    rw [← h,norm_div,sx,gx,div_self hz]
  let w : Circle := ⟨c,mem_sphere_zero_iff_norm.mpr hc'⟩
  refine ⟨w,eigen_iterate hs ?_⟩
  filter_upwards [hc,hr] with x hx hrx
  have ne : g x ≠ 0 := norm_ne_zero_iff.mp (hrx.trans_ne hz)
  exact (div_eq_iff ne).mp hx

end Dynamics.JointRotation.Diagonal
