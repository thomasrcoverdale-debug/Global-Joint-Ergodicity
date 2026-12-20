import Dynamics.SixthLatticeWitness

/-! # Orthogonal projection paired with arbitrary bounded pure products -/
open MeasureTheory Filter Topology
open scoped Classical ComplexConjugate InnerProductSpace
noncomputable section
namespace Dynamics.JointRotation.Join.Single
open Diagonal
variable {ι X : Type} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X}
set_option maxHeartbeats 1200000

theorem project_pair {f g : X → ℂ} (hf : Measurable f) (bf : ∀ x, ‖f x‖ ≤ 1)
    (hg : BM g) (me : AEStronglyMeasurable[eigenField μ U] g μ) :
    (∫ x, project μ U f x * g x ∂μ) = ∫ x, f x * g x ∂μ := by
  let h := fun x => conj (g x)
  obtain ⟨mg,C,_,bg⟩ := hg
  have ih : MemLp h 2 μ := MemLp.of_bound
    (Complex.continuous_conj.measurable.comp mg).aestronglyMeasurable C
    (ae_of_all _ fun x => by simpa [h] using bg x)
  have mh : AEStronglyMeasurable[eigenField μ U] h μ := by
    obtain ⟨l,ml,el⟩ := me
    exact ⟨_,Complex.continuous_conj.comp_stronglyMeasurable ml,
      el.mono fun _ e => congrArg (starRingEnd ℂ) e⟩
  have fi : MemLp f 2 μ := MemLp.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ bf)
  let V := ih.toLp h
  let F := fi.toLp f
  let P := condExpL2 ℂ ℂ (eigenField_le μ U) F
  have hV : AEStronglyMeasurable[eigenField μ U] V μ := mh.congr ih.coeFn_toLp.symm
  have eq := inner_condExpL2_eq_inner_fun (𝕜 := ℂ) (eigenField_le μ U) F V hV
  have aux (G : Lp ℂ 2 μ) (a : X → ℂ) (e : G =ᵐ[μ] a) :
      ⟪G,V⟫_ℂ = conj (∫ x, a x * g x ∂μ) := by
    rw [L2.inner_def,← integral_conj]
    apply integral_congr_ae
    filter_upwards [e,ih.coeFn_toLp] with x hx hy
    change V x = conj (g x) at hy
    rw [RCLike.inner_apply,hx,hy,map_mul,mul_comm]
  apply (starRingEnd ℂ).injective
  exact (aux P _ ((fi.condExpL2_ae_eq_condExp (𝕜 := ℂ) (eigenField_le μ U)).trans
    (project_ae U hf bf).symm)).symm.trans (eq.trans (aux F _ fi.coeFn_toLp))

theorem arbitrary_pair (erg : ∀ i, Ergodic (U i) μ)
    (inv : ∀ i, Measurable ⇑(U i)⁻¹) (co : ∀ i j, Commute (U i) (U j))
    (a : ι) {f : X → ℂ} (hf : BM f) :
    ∃ b, Approx μ (U a) b ∧ ∀ g : X → ℂ, BM g →
      AEStronglyMeasurable[eigenField μ U] g μ →
      (∫ x, b x * g x ∂μ) = ∫ x, f x * g x ∂μ := by
  obtain ⟨mf,C,hC,bf⟩ := hf
  let c : ℂ := ↑(C + 1)
  have pos : 0 < C+1 := by linarith
  have ne : c ≠ 0 := Complex.ofReal_ne_zero.mpr pos.ne'
  let u := fun x => c⁻¹ * f x
  have mu : Measurable u := measurable_const.mul mf
  have bu (x) : ‖u x‖ ≤ 1 := by
    unfold u c
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg pos.le,inv_mul_le_one₀ pos]
    exact (bf x).trans (le_add_of_nonneg_right zero_le_one)
  refine ⟨_,app_mul (project_approx erg inv co a u) c,fun g hg me => ?_⟩
  simp_rw [mul_assoc c]
  rw [integral_const_mul,project_pair mu bu hg me,← integral_const_mul]
  simp only [u,← mul_assoc,mul_inv_cancel₀ ne,one_mul]

end Dynamics.JointRotation.Join.Single
