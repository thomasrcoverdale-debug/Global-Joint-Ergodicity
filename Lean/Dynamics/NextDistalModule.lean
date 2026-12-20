import Dynamics.AdvanceExtensionLaw
import Dynamics.NextDistalDecay
import Mathlib.MeasureTheory.Function.L2Space

/-! # Relative mixing tested against moving coefficients

Absolute-mean decay of the conditional correlations against the translates
of a single real test implies scalar decay against *any* fixed L² vector,
even after multiplying each translate by a different unit-bounded weight
from the conditioning field. -/

noncomputable section
open MeasureTheory Filter Topology Finset
open scoped Classical InnerProductSpace
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Relative
variable {Ω : Type} {K : MeasurableSpace Ω} {m : MeasurableSpace Ω}
  {μ : Measure Ω} {f g : Ω → ℝ} {a : ℕ → Ω → ℝ} {T : ℕ → Ω → Ω}

theorem inner_L2 (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪hf.toLp f, hg.toLp g⟫_ℝ = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  simp [RCLike.inner_apply, hx, hy, mul_comm]

variable [IsFiniteMeasure μ]

theorem conditional_bound (hk : K ≤ m) {b : Ω → ℝ}
    (hb : StronglyMeasurable[K] b) (bb : ∀ᵐ x ∂μ, ‖b x‖ ≤ 1) (hf : Integrable f μ) :
    |∫ x, (b * f) x ∂μ| ≤ ∫ x, ‖μ[f|K] x‖ ∂μ := by
  have hi : Integrable (b * f) μ := hf.bdd_mul' (hb.mono hk).aestronglyMeasurable bb
  have he := condExp_mul_of_stronglyMeasurable_left hb hi hf
  have hi' : Integrable (b * μ[f|K]) μ := integrable_condExp.congr he
  rw [← integral_condExp hk, integral_congr_ae he, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono_ae hi'.norm integrable_condExp.norm ?_)
  filter_upwards [bb] with x hx
  simp only [Pi.mul_apply, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) hx

/-- The diagonal correlations to be established using a centered plane. -/
def RowMix (μ : @Measure Ω m) (T : ℕ → Ω → Ω) (K : MeasurableSpace Ω)
    (f : Ω → ℝ) : Prop :=
  ∀ k, Decays (fun n => ∫ x, ‖μ[(f ∘ T n) * (f ∘ T k)|K] x‖ ∂μ)

theorem RowMix.weighted (mix : RowMix μ T K f) (hk : K ≤ m)
    (ht : ∀ n, MeasurePreserving (T n) μ μ) (hf : StronglyMeasurable[m] f)
    {C : ℝ} (hc : 0 ≤ C) (fb : ∀ᵐ x ∂μ, ‖f x‖ ≤ C)
    (ha : ∀ n, StronglyMeasurable[K] (a n)) (ab : ∀ n, ∀ᵐ x ∂μ, ‖a n x‖ ≤ 1)
    {w : Ω → ℝ} (hw : MemLp w 2 μ) :
    Decays (fun n => ∫ x, (a n x * f (T n x)) * w x ∂μ) := by
  let u (n) := a n * (f ∘ T n)
  have fm (n) := hf.comp_measurable (ht n).measurable
  have bt (n) : ∀ᵐ x ∂μ, ‖(f ∘ T n) x‖ ≤ C :=
    (ht n).quasiMeasurePreserving.tendsto_ae.eventually fb
  have ft (n) : MemLp (f ∘ T n) 2 μ := MemLp.of_bound (fm n).aestronglyMeasurable C (bt n)
  have bu (n) : ∀ᵐ x ∂μ, ‖u n x‖ ≤ C := by
    filter_upwards [ab n,bt n] with x hx hy
    rw [show u n = a n * (f ∘ T n) from rfl, Pi.mul_apply, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans hy
  have hu (n) : MemLp (u n) 2 μ := MemLp.of_bound
    (((ha n).mono hk).mul (fm n)).aestronglyMeasurable C (bu n)
  let v (n) := (hu n).toLp (u n)
  have bv (n) : ‖v n‖ ≤ (measureUnivNNReal μ : ℝ) ^
      (2 : ENNReal).toReal⁻¹ * C := by
    apply Lp.norm_le_of_ae_bound hc
    filter_upwards [(hu n).coeFn_toLp,bu n] with x hx hy
    exact hx.symm ▸ hy
  have rows (k) : Decays (fun n => ⟪v n,v k⟫_ℝ) := by
    refine (mix k).mono fun n => ?_
    rw [inner_L2 (hu n) (hu k)]
    have eq : (fun x => u n x * u k x) =
        (a n * a k) * ((f ∘ T n) * (f ∘ T k)) := by
      funext x
      exact mul_mul_mul_comm _ _ _ _
    rw [eq]
    refine le_trans (conditional_bound hk ((ha n).mul (ha k)) ?_
      ((ft n).integrable_mul (ft k))) (le_abs_self _)
    filter_upwards [ab n,ab k] with x hx hy
    rw [Pi.mul_apply,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans hy
  have h := Decays.from_rows v bv rows (hw.toLp w)
  simp_rw [v,fun n => inner_L2 (hu n) hw] at h
  exact h

end Dynamics.JointRotation.Join.Saturation.Inverse.Relative
