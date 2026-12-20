import Dynamics.SixthIsolateTransport
import Dynamics.SixthIsolateMeasurable

/-! # The transport and isolation lemma on a counted label space
The operator P is the kernel average, while Q is the common projection.
Their roles are distinct. -/

open MeasureTheory ProbabilityTheory Filter ContinuousLinearMap TopologicalSpace
open scoped Classical InnerProductSpace InnerProduct ENNReal
noncomputable section
namespace Dynamics.Joint.Strip.Labels.Names

variable {Ω U Z : Type} [MeasurableSpace Ω] [MeasurableSpace U] [MeasurableSpace Z]
    {ξ : Measure Z} [SigmaFinite ξ] [MeasurableSpace.CountablyGenerated Z]
    {P Q : Lp ℂ 2 ξ →L[ℂ] Lp ℂ 2 ξ}
    {w : Z → Lp ℂ 2 ξ}

local instance : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩

theorem common_range (right : ∀ v, P (Q v) = P v) (symm : Q† = Q)
    (row : ∀ v : Lp ℂ 2 ξ, ∀ᵐ z ∂ξ, P v z = ⟪w z,v⟫_ℂ) :
    ∀ᵐ z ∂ξ, Q (w z) = w z := by
  have test (v : Lp ℂ 2 ξ) : ∀ᵐ z ∂ξ, ⟪Q (w z),v⟫_ℂ = ⟪w z,v⟫_ℂ := by
    filter_upwards [row v,row (Q v)] with z hz hy
    rw [← symm,adjoint_inner_left,← hy,← hz,right]
  filter_upwards [ae_all_iff.mpr fun n => test (denseSeq (Lp ℂ 2 ξ) n)] with z hz
  have he : (fun v => ⟪Q (w z),v⟫_ℂ) = (fun v => ⟪w z,v⟫_ℂ) :=
    (denseRange_denseSeq _).equalizer (continuous_const.inner continuous_id)
      (continuous_const.inner continuous_id) (funext hz)
  exact ext_inner_right ℂ fun v => congrFun he v

variable [MeasurableSpace (Lp ℂ 2 ξ)] [BorelSpace (Lp ℂ 2 ξ)] [MeasurableSingletonClass Z]
    {μ : Measure U} {K : Kernel U Z} {I : U → Type} {lab : ∀ u, I u → Z}
    {R : Kernel Z Z} [IsMarkovKernel R]

set_option maxHeartbeats 1500000 in
theorem transport_isolation {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (bound : ∀ᵐ z ∂ξ, R z ≤ c • ξ) (stat : R ∘ₘ ξ = ξ)
    (law : K ∘ₘ μ = ξ) (rows : ∀ᵐ u ∂μ, K u = Measure.sum (fun i => Measure.dirac (lab u i)))
    (op : ∀ v : Lp ℂ 2 ξ, ∀ᵐ z ∂ξ, P v z = ∫ y, v y ∂R z)
    (left : ∀ v, Q (P v) = P v) (right : ∀ v, P (Q v) = P v) (symm : Q† = Q) :
    ∃ w : Z → Lp ℂ 2 ξ, Measurable w ∧
      (∀ v : Lp ℂ 2 ξ, ∀ᵐ z ∂ξ, P v z = ⟪w z,v⟫_ℂ) ∧
      (∀ᵐ z ∂ξ, Q (w z) = w z) ∧
      (∃ h : Lp ℂ 2 ξ → ℝ, Continuous h ∧ ∀ᵐ u ∂μ,
        (∀ a, 0 < h (w (lab u a))) ∧ Summable (fun a => (h (w (lab u a))) ^ 2) ∧
        ∀ j, {i | w (lab u i) = w (lab u j)}.Finite ∧
          ∃ r > (0:ℝ), ∀ i, dist (w (lab u i)) (w (lab u j)) < r →
            w (lab u i) = w (lab u j)) ∧
      ∀ (τ : Measure Ω) (x y : Ω → Z) (M : Lp ℂ 2 ξ →L[ℂ] Lp ℂ 2 ξ),
        MeasurePreserving x τ ξ → MeasurePreserving y τ ξ →
        (∀ v b : Lp ℂ 2 ξ, ⟪M v,b⟫_ℂ = ∫ a, ⟪v (y a),b (x a)⟫_ℂ ∂τ) →
        (∀ v, Q v = v → ‖M v‖ = ‖v‖) → (∀ v, M (P v) = P (M v)) →
        ∀ᵐ a ∂τ, w (y a) = (M†) (w (x a)) := by
  obtain ⟨w,mw,ew,coord⟩ := from_domination hc bound stat law rows
  have row (v : Lp ℂ 2 ξ) : ∀ᵐ z ∂ξ, P v z = ⟪w z,v⟫_ℂ := by
    filter_upwards [ew,op v] with z hz hv using hv.trans (hz v).symm
  refine ⟨w,mw,row,common_range right symm row,coord,?_⟩
  intro τ x y M hx hy pair norm comm
  exact transport hx hy pair (fun v => norm _ (left v)) comm row

end Dynamics.Joint.Strip.Labels.Names
