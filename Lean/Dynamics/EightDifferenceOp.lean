import Dynamics.EightDifferenceEnergy
import Dynamics.NextMean
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Countable averages on the full Hilbert space

The series converges absolutely in norm on L² and is a contraction.
Bounded representatives recover the pointwise series almost everywhere. -/
open MeasureTheory Filter Topology Finset
open scoped Classical InnerProductSpace
noncomputable section
namespace Dynamics.JointRotation.Difference
open Convergence
set_option maxHeartbeats 760000
variable {A X : Type} [MeasurableSpace X] {μ : Measure X} {q : A → ℝ} {S : A → X → X}

def op (μ : Measure X) (q : A → ℝ) (S : A → X → X) (v : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  ∑' a, (q a:ℂ) • element μ (fun x => v (S a x))

theorem pull_eq {T : X → X} (p : MeasurePreserving T μ μ) (v : Lp ℂ 2 μ) :
    element μ (fun x => v (T x)) = Lp.compMeasurePreserving T p v := by
  have m : MemLp (fun x => v (T x)) 2 μ := (Lp.memLp v).comp_measurePreserving p
  rw [element,dif_pos m]
  exact Lp.ext (m.coeFn_toLp.trans (Lp.coeFn_compMeasurePreserving v p).symm)

theorem abs_sum (hq : prob q) (p : ∀ a, MeasurePreserving (S a) μ μ) (v : Lp ℂ 2 μ) :
    HasSum (fun a => ‖(q a : ℂ) • element μ (fun x => v (S a x))‖) ‖v‖ := by
  simp only [norm_smul, pull_eq (p _),Lp.norm_compMeasurePreserving,Complex.norm_real,
    Real.norm_of_nonneg (hq.1 _)]
  simpa using hq.2.mul_right ‖v‖

theorem contraction (hq : prob q) (p : ∀ a, MeasurePreserving (S a) μ μ) (v w : Lp ℂ 2 μ) :
    dist (op μ q S v) (op μ q S w) ≤ dist v w := by
  rw [dist_eq_norm,dist_eq_norm,op,op,
    ← (abs_sum hq p v).summable.of_norm.tsum_sub (abs_sum hq p w).summable.of_norm]
  have e (a) : (q a:ℂ) • element μ (fun x => v (S a x)) -
      (q a:ℂ) • element μ (fun x => w (S a x)) =
      (q a:ℂ) • element μ (fun x => (v-w) (S a x)) := by
    rw [← smul_sub,pull_eq (p a),pull_eq (p a),pull_eq (p a),map_sub]
  simp_rw [e]
  exact (norm_tsum_le_tsum_norm (abs_sum hq p (v-w)).summable).trans_eq
    (abs_sum hq p (v-w)).tsum_eq

theorem coe_finset (p : ∀ a, MeasurePreserving (S a) μ μ) {v : Lp ℂ 2 μ}
    {f : X → ℂ} (e : ⇑v =ᵐ[μ] f) (q : A → ℝ) (s : Finset A) :
    ⇑(∑ a ∈ s, (q a:ℂ) • element μ (fun x => v (S a x))) =ᵐ[μ]
      fun x => ∑ a ∈ s, (q a:ℂ) * f (S a x) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact Lp.coeFn_zero _ _ _
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    rw [pull_eq (p a)]
    filter_upwards [ih,Lp.coeFn_add ((q a:ℂ) • Lp.compMeasurePreserving (S a) (p a) v)
      (∑ b ∈ s, (q b:ℂ) • element μ (fun x => v (S b x))),
      Lp.coeFn_smul (q a:ℂ) (Lp.compMeasurePreserving (S a) (p a) v),
      (Lp.coeFn_compMeasurePreserving v (p a)).trans ((p a).quasiMeasurePreserving.ae_eq e)]
      with x hx hsum hsm he
    rw [hsum,Pi.add_apply,hx,hsm,Pi.smul_apply,he,Function.comp_apply,smul_eq_mul]

theorem coe_op [Countable A] (hq : prob q) (p : ∀ a, MeasurePreserving (S a) μ μ)
    {v : Lp ℂ 2 μ} {f : X → ℂ} (e : ⇑v =ᵐ[μ] f) (hf : BM f) :
    ⇑(op μ q S v) =ᵐ[μ] fun x => expect q (fun a => f (S a x)) := by
  have lim : Tendsto (fun s : Finset A =>
      ∑ a ∈ s, (q a:ℂ) • element μ (fun x => v (S a x))) atTop (𝓝 (op μ q S v)) :=
    (abs_sum hq p v).summable.of_norm.hasSum
  obtain ⟨s,hs,ha⟩ := (tendstoInMeasure_of_tendsto_Lp lim).exists_seq_tendsto_ae'
  obtain ⟨C,_,h⟩ := hf.2
  filter_upwards [ha, ae_all_iff.mpr fun n => coe_finset p e q (s n)] with x hx he
  have point := (bounded_sum hq (f := fun a => f (S a x)) (fun _ => h _)).1.of_norm.hasSum
  exact tendsto_nhds_unique (hx.congr' (Eventually.of_forall he)) (point.comp hs)

end Dynamics.JointRotation.Difference
