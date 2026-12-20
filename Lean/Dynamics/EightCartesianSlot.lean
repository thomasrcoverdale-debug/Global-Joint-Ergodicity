import Dynamics.EightSeqReduction
import Dynamics.NextFixed
import Dynamics.JoinKron

/-! # A scalar slot with arbitrary bounded lattice weights
Reduction to the characteristic factor will be used only in one slot.
The relevant Fourier tests here are just the eigenvalues of that slot. -/
open Filter MeasureTheory Topology Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation.Cartesian
open Diagonal
set_option maxHeartbeats 1300000

variable {ι X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {ρ : ℕ → Times ι → ℝ} {q : Times ι → ℝ} {T : Equiv.Perm X}
    {f g k : X → ℂ} {w : Times ι → ℂ} {A B : ℝ} {i : ι}

def point (μ : Measure X) (T : Equiv.Perm X) (f g : X → ℂ) (n : ℤ) :=
  ∫ x, g ((T ^ n) x) * conj (f x) ∂μ

def sample (μ : Measure X) (T : Equiv.Perm X) (f g : X → ℂ) (i : ι)
    (q : Times ι → ℝ) (w : Times ι → ℂ) :=
  expect q fun m => w m * point μ T f g (m i)

theorem point_le (ht : Pres μ T) (bf : ∀ x, ‖f x‖ ≤ B) (hg : BM g) (n : ℤ) :
    ‖point μ T f g n‖ ≤ B * ∫ x, ‖g x‖ ∂μ := by
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← ht.integral n (fun x => ‖g x‖),← integral_const_mul]
  have hi : Integrable (fun x => g ((T ^ n) x)) μ :=
    by
      obtain ⟨mg,C,hc,bc⟩ := hg
      exact BM.int ⟨mg.comp (ht n).measurable,C,hc,fun x => bc _⟩
  refine integral_mono_of_nonneg (ae_of_all μ fun _ => norm_nonneg _) (hi.norm.const_mul B)
    (ae_of_all μ fun x => ?_)
  simp only [norm_mul,Complex.norm_conj]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (bf x) (norm_nonneg _)

theorem weighted_le (ht : Pres μ T) (bf : ∀ x, ‖f x‖ ≤ B) (hg : BM g)
    (ha : 0 ≤ A) (hw : ∀ m, ‖w m‖ ≤ A) (m : Times ι) :
    ‖w m * point μ T f g (m i)‖ ≤ A * B * ∫ x, ‖g x‖ ∂μ := by
  rw [norm_mul,mul_assoc]
  exact mul_le_mul (hw m) (point_le ht bf hg _) (norm_nonneg _) ha

theorem point_add (ht : Pres μ T) (hf : BM f) (hg : BM g) (hk : BM k) (n : ℤ) :
    point μ T f (g+k) n = point μ T f g n + point μ T f k n := by
  have hi (v : X → ℂ) (hv : BM v) :
      Integrable (fun x => v ((T ^ n) x) * conj (f x)) μ := by
    obtain ⟨mf,C,hc,bf⟩ := hf
    obtain ⟨mv,D,hd,bv⟩ := hv
    refine BM.int ⟨(mv.comp (ht n).measurable).mul (Complex.continuous_conj.measurable.comp mf),
      D*C,mul_nonneg hd hc,fun x => ?_⟩
    rw [norm_mul,Complex.norm_conj]
    exact mul_le_mul (bv _) (bf _) (norm_nonneg _) hd
  simp only [point,Pi.add_apply,add_mul]
  exact integral_add (hi g hg) (hi k hk)

theorem sample_add (ht : Pres μ T) (hf : BM f) (hg : BM g) (hk : BM k)
    (i : ι) (hq : Law q) (ha : 0 ≤ A) (hw : ∀ m, ‖w m‖ ≤ A) :
    sample μ T f (g+k) i q w = sample μ T f g i q w + sample μ T f k i q w := by
  obtain ⟨B,_,bf⟩ := hf.2
  simp only [sample,point_add ht hf hg hk,expect,mul_add]
  exact ((bounded_sum hq (weighted_le (i := i) ht bf hg ha hw)).1.of_norm).tsum_add
    ((bounded_sum hq (weighted_le (i := i) ht bf hk ha hw)).1.of_norm)

theorem sample_limit (hl : ∀ n, Law (ρ n)) (he : Ergodic T μ) (ht : Pres μ T)
    (hf : BM f) (hg : Approx μ T g) (ha : 0 ≤ A) (hw : ∀ m, ‖w m‖ ≤ A)
    {c : ℂ} (h : ∀ z ∈ eigenSet μ T,
      Tendsto (fun n => expect (ρ n) (fun t => w t * (z : ℂ) ^ t i)) atTop
        (𝓝 (if z = 1 then c else 0))) :
    Tendsto (fun n => sample μ T f g i (ρ n) w) atTop
      (𝓝 (c * (∫ x, g x ∂μ) * conj (∫ x, f x ∂μ))) := by
  let L := fun p : X → ℂ => c * (∫ x, p x ∂μ) * conj (∫ x, f x ∂μ)
  have poly (p) (hp : Poly μ T p) :
      Tendsto (fun n => sample μ T f p i (ρ n) w) atTop (𝓝 (L p)) := by
    induction hp with
    | @atom p hp =>
      obtain ⟨z,hz,ev⟩ := hp.choose_actual ht
      let d := ∫ x, p x * conj (f x) ∂μ
      have e (n : ℤ) : point μ T f p n = (z:ℂ)^n * d := by
        unfold point d
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [ev n] with x hx
        simp only [hx,mul_assoc]
      have eq : L p = (if z = 1 then c else 0) * d := by
        by_cases h1 : z = 1
        · subst z
          have eqd : d = (∫ x, p x ∂μ) * conj (∫ x, f x ∂μ) := by
            rw [← integral_conj,← integral_const_mul]
            apply integral_congr_ae
            filter_upwards [Eigen.trivial he hp.1 ev] with x hx
            rw [hx]
          simp [L,eqd,mul_assoc]
        · simp [L,h1,Eigen.zero_mean ht h1 ev]
      rw [eq]
      refine ((h z hz).mul_const d).congr (fun n => ?_)
      simp only [sample,e,expect,← tsum_mul_right,mul_assoc]
    | @add p r hp hr ih ik =>
      have eq : L (p+r) = L p + L r := by
        simp only [L,Pi.add_apply,integral_add hp.bm.int hr.bm.int,mul_add,add_mul]
      rw [eq]
      exact (ih.add ik).congr fun n => (sample_add ht hf hp.bm hr.bm i (hl n) ha hw).symm
  obtain ⟨B,hb,bf⟩ := hf.2
  let D := A * B + ‖c‖ * ‖∫ x, f x ∂μ‖
  have hd : 0 < D + 1 := by unfold D; positivity
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨p,hp,cl⟩ := hg.2 (ε / 2 / (D+1)) (by positivity)
  have sub := hg.1.sub hp.bm
  have small : D * (∫ x, ‖g x - p x‖ ∂μ) < ε/2 := by
    have nn : 0 ≤ ∫ x, ‖g x - p x‖ ∂μ := integral_nonneg fun _ => norm_nonneg _
    linarith [(lt_div_iff₀ hd).mp cl]
  have eL : L g = L p + L (g-p) := by
    simp only [L,Pi.sub_apply,integral_sub hg.1.int hp.bm.int]
    ring
  have bL : ‖L (g-p)‖ ≤ ‖c‖ * ‖∫ x, f x ∂μ‖ * (∫ x, ‖g x - p x‖ ∂μ) := by
    rw [show L (g-p) = _ from rfl,norm_mul,norm_mul,Complex.norm_conj,mul_right_comm]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
  filter_upwards [Metric.tendsto_nhds.mp (poly p hp) (ε/2) (by positivity)] with n hn
  have b := (bounded_sum (hl n) (weighted_le (i := i) ht bf sub ha hw)).2
  have eq := sample_add ht hf hp.bm sub i (hl n) ha hw
  rw [add_sub_cancel] at eq
  change dist _ (L g) < ε
  rw [eq,eL,dist_eq_norm,add_sub_add_comm]
  refine (norm_add_le _ _).trans_lt ?_
  rw [dist_eq_norm] at hn
  have hsub := (norm_sub_le (sample μ T f (g-p) i (ρ n) w) (L (g-p))).trans (add_le_add b bL)
  simp only [D,add_mul] at small
  exact (add_lt_add hn (hsub.trans_lt small)).trans_eq (add_halves ε)

end Dynamics.JointRotation.Cartesian
