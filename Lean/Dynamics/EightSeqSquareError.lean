import Dynamics.EightSeqSquareWeighted
import Dynamics.EightSeqReduction

/-! # Empirical (16) for individual factors via invariant convergence on the square -/
open Filter MeasureTheory Topology Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Sequences
open Diagonal Convergence Recurrence
set_option maxHeartbeats 1600000

variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {a : ι → ℕ → ℤ} {U : ι → Equiv.Perm X} {f g : ι → X → ℂ} {f₀ : X → ℂ}

theorem Weighted.absolute (h : Weighted a μ U f g)
    (hu : ∀ i, Pres μ (U i)) (h₀ : BM f₀) (hf : ∀ i, BM (f i))
    {p : ι → X → ℂ} (hp : ∀ i, BM (p i)) (ep : ∀ i, g i =ᵐ[μ] p i) :
    Tendsto (fun n => ∑' m, Kuca.empirical (rows a) n m *
      ‖corr μ U f₀ f m - corr μ U f₀ g m‖) atTop (𝓝 0) := by
  rw [corr_congr hu (Filter.EventuallyEq.rfl (f := f₀)) ep]
  refine absolute_error (Kuca.empirical_law (rows a)) hu h₀ hf hp ?_
  intro l d
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨M,hM⟩ := eventually_atTop.mp (h ε he)
  filter_upwards [eventually_ge_atTop M] with n hn
  obtain ⟨w,hw,eq⟩ := dominated_weight
    (q := Kuca.empirical (rows a) n) (l := l n) (fun m => by simpa using (d n).le m)
  let v := fun k => w (fun i => a i k)
  have e (F : ι → X → ℂ) : raw (l n) U F = sequenceAverage a (n+1) v U F := by
    funext x
    simp only [raw,eq,mul_assoc]
    exact Kuca.empirical_mean (rows a) n (fun m => w m * tensor U F m x)
  have eg : ⇑(avg μ U p (l n)) =ᵐ[μ] raw (l n) U g := by
    refine ((d n).rep hu hp).trans ?_
    filter_upwards [average_congr_all_weights hu ep] with x hx
    exact (hx (l n)).symm
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg,
    dist_integral ((d n).rep hu hf) eg,e f,e g]
  exact hM (n+1) (by omega) v (fun _ => hw _)

theorem individual_error (hu : ∀ i, Pres μ (U i))
    (h : ∀ F : ι → X × X → ℂ, (∀ i, BM (F i)) →
      InvariantLimit a (μ.prod μ) (fun i => (U i).prodCongr (U i)) F)
    (h₀ : BM f₀) (hf : ∀ i, BM (f i)) :
    Tendsto (fun n => ∑' m, Kuca.empirical (rows a) n m *
      ‖corr μ U f₀ f m - corr μ U f₀ (fun i => μ[f i|individualField μ (U i)]) m‖)
      atTop (𝓝 0) := by
  choose c v _ hv bv eq using fun i => normalize_bm (hf i)
  let V := fun i (_ : Unit) => U i
  let p := fun i => c i • project μ (V i) (v i)
  have ep (i) : (μ[f i|individualField μ (U i)]) =ᵐ[μ] p i := by
    rw [eq i]
    refine (condExp_smul (μ := μ) (c i) (v i) (eigenField μ (V i))).trans ?_
    filter_upwards [project_ae (μ := μ) (V i) (hv i) (bv i)] with x hx
    simp only [p,Pi.smul_apply,hx]
  have hp (i) : BM (p i) := by
    refine ⟨measurable_const.mul (project_meas μ (V i) (v i)),‖c i‖,norm_nonneg _,fun x => ?_⟩
    simp only [p,Pi.smul_apply,smul_eq_mul,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (project_bound _ _ _ _)
  exact (squareWeighted hu h f hf).absolute hu h₀ hf hp ep

end Dynamics.JointRotation.Sequences
