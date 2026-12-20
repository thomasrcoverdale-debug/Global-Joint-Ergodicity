import Dynamics.NextTests
import Dynamics.NextFactorCommon

/-! Detect a prescribed coefficient by pairing the average with
the product of normalized eigenfunctions. -/
open MeasureTheory Filter Topology Finset
open scoped Classical InnerProductSpace
noncomputable section
namespace Dynamics.JointRotation.Convergence
variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {U : ι → Equiv.Perm X} {ls : ℕ → Times ι → ℂ}
  {ρ : ℕ → Times ι → ℝ} {C : ℝ}

theorem WeakTest.fourier (test : WeakTest μ U ls) (d : ∀ n, Dom (ρ n) C (ls n))
    (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹) : FourierTest μ U ls := by
  intro z hz
  choose v hv ev using hz
  choose g mg bg ng eg using fun i => Diagonal.unit_eigen (he i) (hi i) (hv i) (ev i)
  have hb (i) : BM (g i) := ⟨mg i,1,zero_le_one,bg i⟩
  let w := element μ (fun x => ∏ i, g i x)
  have hw : ⟪w,w⟫_ℂ = 1 := by
    have hn : ‖w‖^2 = (1:ℝ) := by
      rw [square_norm (element_ae (μ:=μ) (prod_bm hb))]
      have h : (fun x => ‖∏ i, g i x‖ ^ 2) =ᵐ[μ] fun _ => (1:ℝ) := by
        filter_upwards [ae_all_iff.mpr ng] with x hx
        simp [norm_prod,hx]
      rw [integral_congr_ae h]
      simp
    rw [inner_self_eq_norm_sq_to_K]
    change (↑‖w‖:ℂ)^2 = 1
    rw [← Complex.ofReal_pow,hn,Complex.ofReal_one]
  obtain ⟨u,tu⟩ := test g hb
  refine ⟨⟪w,u⟫_ℂ,(tu w).congr fun n => ?_⟩
  change ⟪w,avg μ U g (ls n)⟫_ℂ = coeff (ls n) z
  rw [avg_eigen (d n) (fun i => Pres.of_ergodic (he i) (hi i)) hb eg,inner_smul_right,hw,mul_one]

theorem pure_tests (d : ∀ n, Dom (ρ n) C (ls n))
    (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (suff : FourierTest μ U ls → StrongTest μ U ls) :
    (WeakTest μ U ls ↔ StrongTest μ U ls) ∧ (StrongTest μ U ls ↔ FourierTest μ U ls) :=
  ⟨⟨fun h => suff (h.fourier d he hi), StrongTest.weak⟩,
   ⟨fun h => h.weak.fourier d he hi,suff⟩⟩

end Dynamics.JointRotation.Convergence
