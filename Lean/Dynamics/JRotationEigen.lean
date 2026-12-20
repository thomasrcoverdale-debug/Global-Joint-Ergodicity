import Dynamics.JRotationSlot
import Mathlib.Dynamics.Ergodic.Function
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
open Filter MeasureTheory Topology
noncomputable section
namespace Dynamics.JointRotation
variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

variable {r : (ι → ℤ) → ℝ} {U : ι → Equiv.Perm X} {f : ι → X → ℂ}

variable {ρ : ℕ → (ι → ℤ) → ℝ}

/-- A unitary eigenfunction with a bounded measurable representative. -/
def Eigen (μ : Measure X) (V : Equiv.Perm X) (g : X → ℂ) : Prop :=
  BM g ∧ ∃ z : Circle, ∀ n : ℤ, ∀ᵐ x ∂μ, g ((V ^ n) x) = (z : ℂ) ^ n * g x

/-- Finite sums of eigenfunctions. Coefficients are absorbed into the summands. -/
inductive Poly (μ : Measure X) (V : Equiv.Perm X) : (X → ℂ) → Prop
  | atom {g} (h : Eigen μ V g) : Poly μ V g
  | add {g k} (h : Poly μ V g) (h' : Poly μ V k) : Poly μ V (g+k)

/-- L¹ approximation by bounded eigenfunctions. No simultaneous diagonalization
or uniform bound across the approximants is assumed. -/
def Approx (μ : Measure X) (V : Equiv.Perm X) (g : X → ℂ) : Prop :=
  BM g ∧ ∀ ε : ℝ, 0 < ε → ∃ w, Poly μ V w ∧ (∫ x, ‖g x - w x‖ ∂μ) < ε

def Good (μ : Measure X) (ρ : ℕ → (ι → ℤ) → ℝ) (U : ι → Equiv.Perm X) (f : ι → X → ℂ) : Prop :=
  Tendsto (fun n => err μ (ρ n) U f) atTop (𝓝 0)

omit [IsProbabilityMeasure μ] in
theorem Poly.bm {V : Equiv.Perm X} {g} (h : Poly μ V g) : BM g := by
  induction h with
  | atom h => exact h.1
  | add _ _ i j => exact i.add j

omit [IsProbabilityMeasure μ] in
theorem Poly.approx {V : Equiv.Perm X} {g} (h : Poly μ V g) : Approx μ V g :=
  ⟨h.bm, fun ε he => ⟨g,h,by simpa⟩⟩

omit [IsProbabilityMeasure μ] in
theorem Eigen.zero_mean {V : Equiv.Perm X} (hv : Pres μ V) {g : X → ℂ}
    {z : Circle} (hn : z ≠ 1)
    (hz : ∀ n : ℤ, ∀ᵐ x ∂μ, g ((V ^ n) x) = (z : ℂ) ^ n * g x) : (∫ x, g x ∂μ) = 0 := by
  let e : X ≃ᵐ X := ⟨V,by simpa using (hv 1).measurable,by simpa using (hv (-1)).measurable⟩
  have hp : MeasurePreserving V μ μ := by simpa using hv 1
  have heq : (fun x => g (V x)) =ᵐ[μ] (fun x => (z : ℂ) * g x) := by
    simpa using hz 1
  have hi := integral_congr_ae heq
  rw [hp.integral_comp e.measurableEmbedding g, integral_const_mul] at hi
  by_contra h
  exact hn (Circle.coe_eq_one.mp (mul_right_cancel₀ h (hi.symm.trans (one_mul _).symm)))

theorem Eigen.trivial {V : Equiv.Perm X} (hv : Ergodic V μ) {g : X → ℂ} (hg : BM g)
    (hz : ∀ n : ℤ, ∀ᵐ x ∂μ, g ((V ^ n) x) = ((1 : Circle) : ℂ) ^ n * g x) :
    ∀ᵐ x ∂μ, g x = ∫ y, g y ∂μ := by
  have heq : g ∘ V =ᵐ[μ] g := by simpa [Function.comp_def] using hz 1
  obtain ⟨c,h⟩ := hv.ae_eq_const_of_ae_eq_comp₀ hg.1.nullMeasurable heq
  rw [integral_congr_ae h]
  simpa [Function.const] using h

theorem Law.fourier_one (hr : Law r) : fourier r 1 = 1 := by
  simpa [fourier] using (hr.2.mapL (Complex.ofRealCLM)).tsum_eq

theorem good_eigen (hl : ∀ n, Law (ρ n))
    (hF : ∀ θ : ι → Circle, θ ≠ 1 → Tendsto (fun n => fourier (ρ n) θ) atTop (𝓝 0))
    (hu : ∀ i, Pres μ (U i)) (he : ∀ i, Ergodic (U i) μ)
    (hf : ∀ i, Eigen μ (U i) (f i)) : Good μ ρ U f := by
  choose θ hθ using fun i => (hf i).2
  have ha : ∀ᵐ x ∂μ, ∀ i (k : ℤ), f i ((U i ^ k) x) = (θ i : ℂ)^k * f i x :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr (hθ i)
  have fac : ∀ᵐ x ∂μ, ∀ n, average (ρ n) U f x = fourier (ρ n) θ * ∏ i, f i x := by
    filter_upwards [ha] with x hx
    intro n
    unfold average fourier
    rw [← tsum_mul_right]
    refine tsum_congr fun m => ?_
    simp only [hx, Finset.prod_mul_distrib,mul_assoc]
  by_cases h : θ = 1
  · subst θ
    have hm : ∀ᵐ x ∂μ, ∀ i, f i x = ∫ y, f i y ∂μ :=
      ae_all_iff.mpr fun i => Eigen.trivial (he i) (hf i).1 (hθ i)
    have hz (n) : err μ (ρ n) U f = 0 := by
      unfold err
      apply integral_eq_zero_of_ae
      filter_upwards [fac,hm] with x hx hxm
      simp only [hx n,(hl n).fourier_one,one_mul,hxm,target,sub_self,norm_zero,Pi.zero_apply]
    unfold Good
    simp_rw [hz]
    exact tendsto_const_nhds
  · obtain ⟨j,hj⟩ := Function.ne_iff.mp h
    have ht : target μ f = 0 := Finset.prod_eq_zero (Finset.mem_univ j)
      (Eigen.zero_mean (hu j) hj (hθ j))
    choose B _ hb using fun i => (hf i).1.2
    have hb' n : err μ (ρ n) U f ≤ ‖fourier (ρ n) θ‖ * ∏ i, B i := by
      unfold err
      rw [ht]
      have hd : ∀ᵐ x ∂μ, ‖average (ρ n) U f x - 0‖ ≤ ‖fourier (ρ n) θ‖ * ∏ i, B i := by
        filter_upwards [fac] with x hx
        rw [sub_zero,hx,norm_mul,norm_prod]
        exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun _ _ => norm_nonneg _)
          (fun i _ => hb i _)) (norm_nonneg _)
      have hq := integral_mono_of_nonneg (μ := μ)
        (f := fun x => ‖average (ρ n) U f x - 0‖) (ae_of_all μ (fun _ => norm_nonneg _))
        (integrable_const _) hd
      simpa using hq
    refine squeeze_zero (fun n => err_ge μ _ U f) hb' ?_
    simpa using (hF θ h).norm.mul_const (∏ i, B i)

