import Dynamics.FifthCompact
import Dynamics.FifthMaximalPull

/-! # From compact orbits to observables on an invariant tower -/
noncomputable section
open MeasureTheory Filter Topology Finset
open scoped Classical
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Relative
variable {Ω : Type} {Q : MeasurableSpace Ω} {m : MeasurableSpace Ω}
  {μ : Measure Ω} {T : Equiv.Perm Ω} {f : Ω → ℝ}

theorem natural_pres (ht : Pres μ T) (n : ℕ) : MeasurePreserving T^[n] μ μ := by
  simpa only [zpow_natCast,Equiv.Perm.coe_pow] using ht (n:ℤ)

variable [IsFiniteMeasure μ]

theorem invariant_compactField (hq : Q ≤ m) (ht : Pres μ T) (inv : InvariantTop T Q) :
    InvariantTop T (compactField hq (natural_pres ht)) := by
  intro z s hs
  change nearEvents μ Q (fun n => T^[n]) s at hs
  refine ⟨(ht z).measurable hs.1,?_⟩
  intro ε he
  obtain ⟨d,w,a,mw,iw,ma,e⟩ := hs.2 ε he
  refine ⟨d,fun j => w j ∘ ⇑(T^z),fun n => a n ∘ ⇑(T^z),
    fun j => (mw j).comp (ht z).measurable,fun j => Integrable.comp_measurable
      (by rw [(ht z).map_eq]; exact iw j) (ht z).measurable,fun n => (ma n).comp (inv z),fun n => ?_⟩
  refine le_trans (le_of_eq ?_) (e n)
  rw [← ht.integral z (fun x => ‖(s.indicator (fun _ => (1:ℝ)) ∘ T^[n]) x - w (a n x) x‖)]
  apply integral_congr_ae
  filter_upwards with x
  have eq : (T ^ z) (T^[n] x) = T^[n] ((T^z) x) := by
    rw [← Equiv.Perm.coe_pow,← zpow_natCast,← Equiv.Perm.mul_apply,
      ← Equiv.Perm.mul_apply,← zpow_add,← zpow_add,add_comm]
  simp only [Set.indicator,Set.mem_preimage,Function.comp_apply,eq]

omit [IsFiniteMeasure μ] in
theorem Approx.min {u v : ℕ → Ω → ℝ}
    (hu : Approx μ Q u) (hv : Approx μ Q v) (hq : Q ≤ m)
    (iu : ∀ n, Integrable (u n) μ) (iv : ∀ n, Integrable (v n) μ) :
    Approx μ Q (fun n x => min (u n x) (v n x)) := by
  refine hu.binary hv hq iu iv Min.min (measurable_fst.min measurable_snd)
    (fun {_ _} hg hh => hg.inf hh) fun a b c d => ?_
  simp only [Real.norm_eq_abs]
  exact (abs_min_sub_min_le_max _ _ _ _).trans
    (max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _)))

theorem Approx.natScale {u : ℕ → Ω → ℝ} (hu : Approx μ Q u) (hq : Q ≤ m)
    (iu : ∀ n, Integrable (u n) μ) (k : ℕ) :
    Approx μ Q (fun n x => (k:ℝ) * u n x) := by
  induction k with
  | zero => simpa using Approx.const μ Q 0
  | succ k ih =>
    have r := ih.add hu hq (fun n => (iu n).const_mul _) iu
    simpa only [Nat.cast_succ,add_mul,one_mul,Pi.add_def] using r

set_option maxHeartbeats 800000 in
theorem measurable_of_approx {S : ℕ → Ω → Ω} (hq : Q ≤ m)
    (ht : ∀ n, MeasurePreserving (S n) μ μ) (mf : Measurable f) (hi : Integrable f μ)
    (hf : Approx μ Q (fun n => f ∘ S n)) : Measurable[compactField hq ht] f := by
  refine measurable_of_Ioi fun c => ?_
  let s := f ⁻¹' Set.Ioi c
  have hs : MeasurableSet s := mf measurableSet_Ioi
  let v := s.indicator (fun _ => (1:ℝ))
  have iv : Integrable v μ := (integrable_const _).indicator hs
  let u := fun x => max 0 (f x - c)
  have iu : Integrable u μ := (integrable_const (0:ℝ)).sup (hi.sub (integrable_const c))
  have au : Approx μ Q (fun n => u ∘ S n) :=
    (Approx.const μ Q 0).max (hf.sub (Approx.const μ Q c) hq (int_time ht hi)
      (fun _ => integrable_const _)) hq (fun _ => integrable_const _)
      (int_time ht (hi.sub (integrable_const c)))
  let w := fun (k : ℕ) x => min 1 ((k:ℝ) * u x)
  have iw (k) : Integrable (w k) μ := (integrable_const (1:ℝ)).inf (iu.const_mul k)
  have aw (k) : Approx μ Q (fun n => w k ∘ S n) :=
    (Approx.const μ Q 1).min (au.natScale hq (int_time ht iu) k) hq
      (fun _ => integrable_const _) (int_time ht (iu.const_mul k))
  refine ⟨hs,Approx.closed hq ht iv w iw aw ?_⟩
  have lim : ∀ᵐ x ∂μ, Tendsto (fun k => ‖v x - w k x‖) atTop (𝓝 (0:ℝ)) := by
    filter_upwards with x
    apply tendsto_const_nhds.congr'
    by_cases h : c < f x
    · have hp : 0 < u x := lt_max_of_lt_right (sub_pos.mpr h)
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1 / u x))]
        with k hk
      have e : 1 ≤ (k:ℝ) * u x := (div_le_iff₀ hp).mp hk
      have hx : x ∈ s := h
      simp [v,w,hx,min_eq_left e]
    · have e : u x = 0 := max_eq_left (sub_nonpos.mpr (le_of_not_gt h))
      have hx : x ∉ s := h
      filter_upwards with k
      simp [v,w,e,hx]
  have bd (k) : ∀ᵐ x ∂μ, ‖‖v x - w k x‖‖ ≤ (1:ℝ) := by
    filter_upwards with x
    have h0 : 0 ≤ w k x := le_min zero_le_one
      (mul_nonneg (Nat.cast_nonneg _) (le_max_left _ _))
    have h1 : w k x ≤ 1 := min_le_left _ _
    rw [norm_norm,Real.norm_eq_abs,abs_le]; simp only [v,Set.indicator]
    split_ifs <;> constructor <;> linarith
  simpa using tendsto_integral_of_dominated_convergence (μ := μ) (f := fun _ => (0:ℝ))
    (fun _ => (1:ℝ)) (fun k => (iv.sub (iw k)).norm.aestronglyMeasurable) (integrable_const _) bd lim

theorem measurable_distal_of_approx (ht : Pres μ T)
    (tower : Tower μ (fun n => T^[n]) ⊥ (distalField μ T))
    (mf : Measurable f) (hi : Integrable f μ)
    (hf : Approx μ (distalField μ T) (fun n => f ∘ T^[n])) :
    Measurable[distalField μ T] f := by
  have hq := distalField_le μ T
  have inv := invariant_distalField μ T
  have hs := natural_pres ht
  have h := tower.step (le_compactField hq hs inv.nat)
    (fun _ h => h.1) (compact_compactField hq hs)
  exact (measurable_of_approx hq hs mf hi hf).mono
    (h.le_distalField (invariant_compactField hq ht inv)) le_rfl

end Dynamics.JointRotation.Join.Saturation.Inverse.Relative

