import Dynamics.EightDifferenceOp
import Dynamics.AdvanceFullWeights
import Dynamics.JoinGraph
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-! # Strong convergence of difference averages on complex L²

The norm test on centered bounded representatives implies strong
convergence for every Hilbert vector. The abstract extension argument
applies to any countably sampled family of measure-preserving maps. -/
open MeasureTheory Filter Topology Finset
open scoped Classical InnerProductSpace
noncomputable section
namespace Dynamics.JointRotation.Difference
open Convergence
set_option maxHeartbeats 850000
variable {A X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {q : ℕ → A → ℝ} {S : A → X → X}

def projection (v : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  element μ (fun _ => ∫ x, v x ∂μ)

theorem const_ae (μ : Measure X) [IsProbabilityMeasure μ] (c : ℂ) :
    ⇑(element μ (fun _ => c)) =ᵐ[μ] fun _ => c :=
  element_ae ⟨measurable_const,_,norm_nonneg c,fun _ => le_rfl⟩

theorem projection_dist (v w : Lp ℂ 2 μ) :
    dist (projection v) (projection w) ≤ dist v w := by
  let u : Lp ℂ 2 μ := element μ (fun _ => 1)
  have hu : ⇑u =ᵐ[μ] fun _ => (1:ℂ) := const_ae μ 1
  have un : ‖u‖ = 1 := by
    have sq : ‖u‖^2 = 1 := by rw [square_norm hu]; simp
    nlinarith [norm_nonneg u]
  have e (g : Lp ℂ 2 μ) : (∫ x, g x ∂μ) = ⟪u,g⟫_ℂ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hu] with x hx
    simp [hx,RCLike.inner_apply]
  rw [projection,projection,dist_integral (const_ae _ _) (const_ae _ _)]
  simp only [integral_const,show μ.real Set.univ = 1 by simp,one_smul,Real.sqrt_sq (norm_nonneg _)]
  rw [e v,e w,← inner_sub_right,dist_eq_norm]
  exact (norm_inner_le_norm (𝕜 := ℂ) u (v-w)).trans_eq (by rw [un,one_mul])

omit [IsProbabilityMeasure μ] in
theorem bounded_dense (v : Lp ℂ 2 μ) {ε : ℝ} (he : 0 < ε) :
    ∃ w : Lp ℂ 2 μ, dist v w < ε ∧ ∃ g : X → ℂ, BM g ∧ ⇑w =ᵐ[μ] g := by
  obtain ⟨w,hw⟩ := Metric.denseRange_iff.mp
    (Lp.simpleFunc.denseRange (E := ℂ) (μ := μ) (p := 2) (by simp)) v ε he
  let g := Lp.simpleFunc.toSimpleFunc w
  obtain ⟨C,b⟩ := g.exists_forall_norm_le
  exact ⟨w,hw,g,⟨g.measurable,max C 0,le_max_right _ _,
    fun x => (b x).trans (le_max_left _ _)⟩,(Lp.simpleFunc.toSimpleFunc_eq_toFun w).symm⟩

variable [Countable A]

def UnitLimit (μ : Measure X) (q : ℕ → A → ℝ) (S : A → X → X) : Prop :=
  ∀ f : X → ℂ, Measurable f → (∀ x, ‖f x‖ ≤ 1) → (∫ x, f x ∂μ) = 0 →
    Tendsto (fun n => ∫ x, ‖expect (q n) (fun t => f (S t x))‖^2 ∂μ) atTop (𝓝 0)

theorem strong_bounded (hq : ∀ n, prob (q n)) (p : ∀ a, MeasurePreserving (S a) μ μ)
    (test : UnitLimit μ q S) {v : Lp ℂ 2 μ} {g : X → ℂ} (hg : BM g) (e : ⇑v =ᵐ[μ] g) :
    Tendsto (fun n => op μ (q n) S v) atTop (𝓝 (projection v)) := by
  obtain ⟨c,u,hc,mu,bu,eq⟩ := normalize_bm (center_bm μ hg)
  have z : (∫ x, u x ∂μ) = 0 := by
    have h := center_vanish μ hg
    simp only [eq,Pi.smul_apply,integral_smul] at h
    exact (smul_eq_zero.mp h).resolve_left hc
  have lim := ((test u mu bu z).const_mul (‖c‖^2)).sqrt
  rw [mul_zero,Real.sqrt_zero] at lim
  rw [tendsto_iff_dist_tendsto_zero]
  apply lim.congr'
  filter_upwards with n
  rw [projection,dist_integral (coe_op (hq n) p e hg) (const_ae _ _),
    integral_congr_ae e,← integral_const_mul]
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  have cent : expect (q n) (fun a => g (S a x)) - (∫ y, g y ∂μ) =
      c * expect (q n) (fun a => u (S a x)) := by
    obtain ⟨C,_,b⟩ := hg.2
    rw [← Join.expect_const (hq n) (∫ y, g y ∂μ),
      ← Join.expect_sub (hq n) (fun _ => b _) (fun _ => le_refl _),
      ← Join.expect_mul]
    exact congrArg (expect (q n)) (funext fun a => congrFun eq (S a x))
  dsimp only
  rw [cent,norm_mul,mul_pow]

theorem extend_strong (hq : ∀ n, prob (q n)) (p : ∀ a, MeasurePreserving (S a) μ μ)
    (test : UnitLimit μ q S) (v : Lp ℂ 2 μ) :
    Tendsto (fun n => op μ (q n) S v) atTop (𝓝 (projection v)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨w,hw,g,hg,e⟩ := bounded_dense v (show 0 < ε/3 by positivity)
  filter_upwards [Metric.tendsto_nhds.mp (strong_bounded hq p test hg e)
    (ε/3) (by positivity)] with n hn
  refine lt_of_le_of_lt (dist_triangle4 _ (op μ (q n) S w) (projection w) _) ?_
  rw [dist_comm (projection w)]
  linarith [contraction (hq n) p v w, projection_dist v w]

variable {ι : Type} [Fintype ι] {ρ : ℕ → Times ι → ℝ} {U V : Equiv.Perm X}

def Strong (μ : Measure X) (ρ : ℕ → Times ι → ℝ) (U V : Equiv.Perm X) (i j : ι) : Prop :=
  ∀ v : Lp ℂ 2 μ, Tendsto (fun n =>
    ∑' t, (ρ n t:ℂ) • element μ (fun x => v ((U ^ t i * V ^ (-(t j))) x)))
    atTop (𝓝 (element μ (fun _ => ∫ x, v x ∂μ)))

theorem lift_strong (hl : ∀ n, Law (ρ n)) (hu : Pres μ U) (hv : Pres μ V) (i j : ι)
    (h : ∀ f : X → ℂ, Measurable f → (∀ x, ‖f x‖ ≤ 1) → (∫ x, f x ∂μ) = 0 →
      Tendsto (fun n => ∫ x, ‖expect (ρ n) (fun t => f ((U ^ t i * V ^ (-(t j))) x))‖^2 ∂μ)
        atTop (𝓝 0)) : Strong μ ρ U V i j :=
  extend_strong (q := ρ) (S := fun t => ⇑(U ^ t i * V ^ (-(t j))))
    hl (fun t => pres hu hv (t i) (t j)) h

end Dynamics.JointRotation.Difference
