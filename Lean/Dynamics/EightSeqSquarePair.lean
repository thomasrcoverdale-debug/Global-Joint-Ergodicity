import Dynamics.AdvanceOrthogonal
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Invariants

/-! # The Cartesian-square estimate and a vanishing criterion for its invariant factor -/
open Filter MeasureTheory MeasurableSpace Topology Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation.Sequences.Square
open Diagonal Dynamics.Joint.Strip
set_option maxHeartbeats 1300000

variable {X A : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T : Equiv.Perm X} {g : X → ℂ} {q : A → ℝ} {F : A → X → ℂ}

def pair (g : X → ℂ) (x : X × X) := g x.1 * conj (g x.2)

omit [MeasurableSpace X] in
theorem bound (bg : ∀ x, ‖g x‖ ≤ 1) (x : X × X) : ‖pair g x‖ ≤ 1 := by
  rw [pair,norm_mul,Complex.norm_conj]
  exact mul_le_one₀ (bg _) (norm_nonneg _) (bg _)

theorem meas (mg : Measurable g) : Measurable (pair g) :=
  (mg.comp measurable_fst).mul (Complex.continuous_conj.measurable.comp (mg.comp measurable_snd))

omit [MeasurableSpace X] in
theorem zpow_pair (T : Equiv.Perm X) (k : ℤ) :
    (T.prodCongr T : Equiv.Perm (X × X)) ^ k = (T ^ k).prodCongr (T ^ k) := by
  have hp (n : ℕ) : (T.prodCongr T : Equiv.Perm (X × X)) ^ n = (T ^ n).prodCongr (T ^ n) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ,ih,pow_succ]; rfl
  cases k with
  | ofNat n => simpa using hp n
  | negSucc n => rw [zpow_negSucc,zpow_negSucc,hp]; rfl

theorem pres (ht : Pres μ T) : Pres (μ.prod μ) (T.prodCongr T) := by
  intro n
  rw [zpow_pair]
  exact (ht n).prod (ht n)

theorem cov (μ : Measure X) [IsProbabilityMeasure μ] (F : A → X → ℂ) (p : A × A) :
    covariance (μ.prod μ) (fun m => pair (F m)) 0 p = (‖covariance μ F 0 p‖ ^ 2 : ℝ) := by
  simp only [covariance,sub_zero]
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,← integral_conj,← integral_prod_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  simp only [pair,map_mul,starRingEnd_self_apply]
  ring

theorem identity [Countable A] (hq : prob q)
    (hm : ∀ m, Measurable (F m)) (hb : ∀ m x, ‖F m x‖ ≤ 1) :
    energy μ q F = ∫ x, ‖expect q (fun m => pair (F m) x)‖ ^ 2 ∂(μ.prod μ) := by
  have eq := square_identity (μ := μ.prod μ) hq
    (fun m => meas (hm m)) (fun m => bound (hb m)) 0
  simp only [sub_zero,show covariance (μ.prod μ) (fun m => pair (F m)) 0 =
    (fun p => (↑(‖covariance μ F 0 p‖ ^ 2) : ℂ)) from funext (cov μ F),real_expect] at eq
  exact Complex.ofReal_injective eq

theorem invariant_zero (ht : Pres μ T) (mg : Measurable g) (bg : ∀ x, ‖g x‖ ≤ 1)
    (ho : OffKronecker μ T g) :
    (fun _ => (0:ℂ)) =ᵐ[μ.prod μ] condExp (invariants (T.prodCongr T)) (μ.prod μ) (pair g) := by
  let S : Equiv.Perm (X × X) := T.prodCongr T
  let ν := μ.prod μ
  have hp := pres ht
  have b : BM (pair g) := ⟨meas mg,1,zero_le_one,bound bg⟩
  refine ae_eq_condExp_of_forall_setIntegral_eq (invariants_le S) b.int
    (fun _ _ _ => (integrable_const _).integrableOn) ?_ stronglyMeasurable_const.aestronglyMeasurable
  intro s hs _
  obtain ⟨hm,hi⟩ := measurableSet_invariants.mp hs
  have hpow (n : ℤ) (x : X × X) : (S ^ n) x ∈ s ↔ x ∈ s := by
    have k (x) : S x ∈ s ↔ x ∈ s := Set.ext_iff.mp hi x
    induction n using Int.induction_on with
    | hz => simp
    | hp n ih => rw [add_comm,zpow_add,zpow_one,Equiv.Perm.mul_apply,k]; exact ih
    | hn n ih =>
      have j : (S ^ (1:ℤ) * S ^ (-(n:ℤ)-1)) x ∈ s ↔ (S ^ (-(n:ℤ)-1)) x ∈ s := by
        rw [zpow_one]
        exact k _
      rw [← zpow_add] at j
      rw [← j, show (1:ℤ) + (-(n:ℤ)-1) = -n by omega]
      exact ih
  rw [integral_zero,← integral_indicator hm]
  symm
  let c := ∫ x, s.indicator (pair g) x ∂ν
  change c = 0
  by_contra hn
  obtain ⟨r,hr,small⟩ := (ho.spectrum ht ⟨mg,1,zero_le_one,bg⟩).dispersed
    _ (sq_pos_of_pos (norm_pos_iff.mpr hn))
  let f := fun n : ℤ => fun x => g ((T ^ n) x)
  have mf (n) : Measurable (f n) := mg.comp (ht n).measurable
  have bf (n x) : ‖f n x‖ ≤ 1 := bg _
  have small' : energy μ r f < ‖c‖^2 := by simpa only [energy,covariance,sub_zero,f] using small
  rw [identity hr mf bf] at small'
  let H := fun n => s.indicator (pair (f n))
  have mH (n) : Measurable (H n) := (meas (mf n)).indicator hm
  have bH (n x) : ‖H n x‖ ≤ 1 := by
    by_cases hx : x ∈ s
    · unfold H; rw [Set.indicator_of_mem hx]
      exact bound (bf n) x
    · simp [H,hx]
  have eH (n : ℤ) : (∫ x, H n x ∂ν) = c := by
    let e : (X × X) ≃ᵐ (X × X) :=
      ⟨S ^ n,(hp n).measurable,by change Measurable ⇑(S ^ n)⁻¹; rw [← zpow_neg]; exact (hp _).measurable⟩
    refine Eq.trans ?_ ((hp n).integral_comp e.measurableEmbedding (s.indicator (pair g)))
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    change H n x = s.indicator (pair g) ((S ^ n) x)
    have eq : pair g ((S ^ n) x) = pair (f n) x := by unfold S; rw [zpow_pair]; rfl
    by_cases hx : x ∈ s <;> simp [H,Set.indicator,hpow,eq,hx]
  have lower := scalar_shift hr mH bH eH
  rw [square_identity hr mH bH 0,Complex.ofReal_re] at lower
  simp only [sub_zero] at lower
  apply not_le_of_gt small'
  refine lower.trans (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) ?_ ?_)
  · have m : Measurable (fun x => expect r (fun n => pair (f n) x)) := by
      refine measurable_of_tendsto_metrizable' (atTop : Filter (Finset ℤ))
        (fun t => t.measurable_sum (f := fun n x => (r n : ℂ) * pair (f n) x)
          (fun n _ => measurable_const.mul (meas (mf n)))) ?_
      exact tendsto_pi_nhds.mpr fun x =>
        (bounded_sum hr (f := fun n => pair (f n) x) (fun n => bound (bf n) x)).1.of_norm.hasSum
    refine (integrable_const (1:ℝ)).mono' (m.norm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (norm_nonneg _) (bounded_sum hr (f := fun n => pair (f n) x) (fun n => bound (bf n) x)).2
  · refine ae_of_all _ fun x => ?_
    by_cases hx : x ∈ s <;> simp [H,hx,expect,sq_nonneg]

end Dynamics.JointRotation.Sequences.Square
