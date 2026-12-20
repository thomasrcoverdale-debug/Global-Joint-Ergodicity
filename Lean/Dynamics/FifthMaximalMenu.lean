import Dynamics.FifthCompact

/-! # Passing from a relative compact cover to finite menus -/
noncomputable section
open MeasureTheory Filter Finset
open scoped Classical
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Relative
set_option maxHeartbeats 800000
variable {Ω : Type} {Q H J : MeasurableSpace Ω} {m : MeasurableSpace Ω}
  {μ : Measure Ω} {U : ℕ → Ω → Ω}

private theorem sum_menu {I : Type} (hq : Q ≤ m) (f : I → ℕ → Ω → ℝ)
    (hf : ∀ j, Approx μ Q (f j)) (hi : ∀ j n, Integrable (f j n) μ)
    (s : Finset I) : Approx μ Q (∑ j ∈ s, f j) := by
  induction s using Finset.induction with
  | empty =>
    rw [sum_empty]
    intro ε he
    refine ⟨1,fun _ _ => 0,fun _ _ => 0,fun _ => measurable_const,
      fun _ => integrable_zero _ _ _,fun _ => measurable_const,fun n => ?_⟩
    simpa using he.le
  | @insert i s hn ih =>
    rw [sum_insert hn]
    apply (hf i).add ih hq (hi i)
    intro n
    rw [Finset.sum_apply]
    exact integrable_finset_sum' s fun j _ => hi j n

variable [IsFiniteMeasure μ]

theorem CompactOver.approx (hc : CompactOver μ U Q H) (hq : Q ≤ m) (hh : H ≤ m)
    (hu : ∀ n, MeasurePreserving (U n) μ μ)
    {s : Set Ω} (hs : MeasurableSet[H] s) :
    Approx μ Q (fun n => s.indicator (fun _ => (1:ℝ)) ∘ U n) := by
  apply Approx.limit hq (int_time hu ((integrable_const (1:ℝ)).indicator (hh s hs)))
  intro ε he
  obtain ⟨d,w,a,iw,ma,ba,err⟩ := hc s hs ε he
  let b (j : Fin d) := (iw j).aestronglyMeasurable.mk (w j)
  have mb (j) : Measurable (b j) := (iw j).aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have eb (j) : w j =ᵐ[μ] b j := (iw j).aestronglyMeasurable.ae_eq_mk
  have ib (j) : Integrable (b j) μ :=
    ((iw j).integrable (by norm_num)).congr (eb j)
  let f (j : Fin d) (n : ℕ) (x : Ω) := b j x * a n j x
  have af (j) : Approx μ Q (f j) :=
    Approx.weight hq (mb j) (ib j) (u := fun n => a n j)
      (fun n => (ma n j).measurable) (fun n => ba n j)
  have fi (j n) : Integrable (f j n) μ := by
    simpa only [f,mul_comm] using (ib j).bdd_mul' ((ma n j).mono hq).aestronglyMeasurable (ba n j)
  refine ⟨_,sum_menu hq f af fi univ,fun n => ?_,fun n => ?_⟩
  · rw [Finset.sum_apply]
    exact integrable_finset_sum' _ fun j _ => fi j n
  · refine le_trans (le_of_eq ?_) (err n)
    apply integral_congr_ae
    filter_upwards [ae_all_iff.mpr eb] with x hx
    simp only [Finset.sum_apply,f,hx,Function.comp_apply,mul_comm]


theorem CompactOver.le_compactField (hc : CompactOver μ U Q H) (hq : Q ≤ m) (hh : H ≤ m)
    (hu : ∀ n, MeasurePreserving (U n) μ μ) : H ≤ compactField hq hu :=
  fun s hs => ⟨hh s hs,hc.approx hq hh hu hs⟩

omit [IsFiniteMeasure μ] in
theorem compactOver_increase (hc : CompactOver μ U Q H) (h : Q ≤ J) :
    CompactOver μ U J H := by
  intro s hs ε he
  obtain ⟨d,w,a,iw,ma,ba,err⟩ := hc s hs ε he
  exact ⟨d,w,a,iw,fun n j => (ma n j).mono h,ba,err⟩

theorem CompactOver.join (hc : CompactOver μ U Q H)
    (hq : Q ≤ m) (hh : H ≤ m) (hj : J ≤ m)
    (hu : ∀ n, MeasurePreserving (U n) μ μ) (inv : ∀ n, Measurable[J,J] (U n)) :
    CompactOver μ U (J ⊔ Q) (J ⊔ H) := by
  have jq : J ⊔ Q ≤ m := sup_le hj hq
  have low : CompactOver μ U J J := fun s hs =>
    compact_compactField hj hu s (Relative.le_compactField hj hu inv s hs)
  have l := (compactOver_increase low (le_sup_left (b := Q))).le_compactField jq hj hu
  have r := (compactOver_increase hc (le_sup_right (a := J))).le_compactField jq hh hu
  exact fun s hs => compact_compactField jq hu s (sup_le l r s hs)

end Dynamics.JointRotation.Join.Saturation.Inverse.Relative
