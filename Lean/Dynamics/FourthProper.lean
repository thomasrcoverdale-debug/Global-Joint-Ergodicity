import Dynamics.FourthLayout
import Dynamics.FourthCoding
import Dynamics.FourthCondition
import Dynamics.FourthCell
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator

/-! Proper products after conditioning on all rotation coordinates.
A joint parameter event is read back from each participating cell. -/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join
open Diagonal
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 1024

section Products
variable {I K ι Q : Type} [Fintype I] [MeasurableSpace K] [MeasurableSpace Q]
  {γ : ProbabilityMeasure (I → K)} {m : Measure K} [IsProbabilityMeasure m]
  {V : ι → Equiv.Perm K} {d : K → ℕ → Bool} {p : (I → K) → Q}

/-- Tensor projection before disintegrating. -/
def ProperProjections (γ : ProbabilityMeasure (I → K)) (m : Measure K)
    (V : ι → Equiv.Perm K) : Prop :=
  ∀ t : Finset I, t ≠ univ → ∀ f : I → K → ℂ, (∀ i, Measurable (f i)) →
    (∀ i y, ‖f i y‖ ≤ 1) →
      (∫ y, ∏ i ∈ t, f i (y i) ∂γ.toMeasure) =
      ∫ y, ∏ i ∈ t, project m V (f i) (y i) ∂γ.toMeasure

theorem ProperProjections.restricted (H : ProperProjections γ m V)
    (hs : Sides m γ) (hd : FactorCode m (eigenField m V) d)
    (hp : Measurable p)
    (link : ∀ i : I, ∃ q : (ℕ → Bool) → Q, Measurable q ∧
      ∀ᵐ y ∂γ.toMeasure, p y = q (d (y i)))
    {t : Finset I} (ht : t ≠ univ) (ne : t.Nonempty)
    {f : I → K → ℂ} (hf : ∀ i, Measurable (f i)) (bf : ∀ i y, ‖f i y‖ ≤ 1)
    (a : Set Q) (ha : MeasurableSet a) :
    (∫ y in p ⁻¹' a, ∏ i ∈ t, f i (y i) ∂γ.toMeasure) =
      ∫ y in p ⁻¹' a, ∏ i ∈ t, project m V (f i) (y i) ∂γ.toMeasure := by
  choose q mq eq using link
  let A (i : I) := d ⁻¹' (q i ⁻¹' a)
  have mA i : MeasurableSet[eigenField m V] (A i) := hd.measurable (mq i ha)
  let g (i : I) := (A i).indicator (f i)
  have mg i : Measurable (g i) := (hf i).indicator (hd.le _ (mA i))
  have bg (i) (x) : ‖g i x‖ ≤ 1 := by
    by_cases hx : x ∈ A i
    · simpa [g,hx] using bf i x
    · simp [g,hx]
  have key i : project m V (g i) =ᵐ[m] (A i).indicator (project m V (f i)) := by
    have hm : BM (f i) := ⟨hf i,1,zero_le_one,bf i⟩
    refine (project_ae V (mg i) (bg i)).trans ((condExp_indicator hm.int (mA i)).trans ?_)
    filter_upwards [project_ae (μ := m) V (hf i) (bf i)] with z hz
    by_cases h : z ∈ A i <;> simp [h,hz]
  have pane (v : I → K → ℂ) : (p ⁻¹' a).indicator (fun y => ∏ i ∈ t, v i (y i)) =ᵐ[γ.toMeasure]
      fun y => ∏ i ∈ t, (A i).indicator (v i) (y i) := by
    filter_upwards [ae_all_iff.mpr eq] with y hy
    by_cases h : p y ∈ a
    · rw [Set.indicator_of_mem (show y ∈ p ⁻¹' a from h)]
      exact prod_congr rfl fun i _ => (Set.indicator_of_mem (show y i ∈ A i from
        (show q i (d (y i)) ∈ a by rw [← hy i]; exact h)) _).symm
    · rw [Set.indicator_of_not_mem (show y ∉ p ⁻¹' a from h)]
      obtain ⟨i,hi⟩ := ne
      exact (prod_eq_zero hi (Set.indicator_of_not_mem (show y i ∉ A i from
        (show q i (d (y i)) ∉ a by rw [← hy i]; exact h)) _)).symm
  rw [← integral_indicator (hp ha),← integral_indicator (hp ha),
    integral_congr_ae (pane f),integral_congr_ae (pane (fun i => project m V (f i)))]
  refine (H t ht g mg bg).trans (integral_congr_ae ?_)
  have eqi i : ∀ᵐ y ∂γ.toMeasure, project m V (g i) (y i) =
      (A i).indicator (project m V (f i)) (y i) := by
    have hy : MeasurePreserving (fun y : I → K => y i) γ.toMeasure m :=
      ⟨measurable_pi_apply _,hs i⟩
    exact hy.quasiMeasurePreserving.ae_eq_comp (key i)
  filter_upwards [ae_all_iff.mpr eqi] with y hy
  exact prod_congr rfl (fun i _ => hy i)

def rotationTuple (d : K → ℕ → Bool) (y : I → K) (i : I) := d (y i)

omit [Fintype I] in
theorem rotationTuple.meas (hd : Measurable d) : Measurable (rotationTuple (I := I) d) :=
  measurable_pi_lambda _ fun _ => hd.comp (measurable_pi_apply _)

/-- Disintegrate at the whole list of rotation parameters. -/
theorem ProperProjections.conditional [StandardBorelSpace K] [Nonempty K]
    (H : ProperProjections γ m V) (hs : Sides m γ)
    (hd : FactorCode m (eigenField m V) d)
    (link : ∀ i : I, ∃ q : (ℕ → Bool) → I → ℕ → Bool, Measurable q ∧
      ∀ᵐ y ∂γ.toMeasure, rotationTuple d y = q (d (y i)))
    (t : Finset I) (ht : t ≠ univ) (f : I → K → ℂ)
    (hf : ∀ i, Measurable (f i)) (bf : ∀ i y, ‖f i y‖ ≤ 1) :
    ∀ᵐ q ∂γ.toMeasure.map (rotationTuple d),
      (∫ y, ∏ i ∈ t, f i (y i) ∂cells γ.toMeasure (rotationTuple d) q) =
      ∏ i ∈ t, ∫ z, f i z ∂cells m d (q i) := by
  rcases t.eq_empty_or_nonempty with he|ne
  · subst t
    simp
  have md := hd.measurable.mono hd.le le_rfl
  have mp := rotationTuple.meas (I := I) md
  let F (i : I) (u : ℕ → Bool) := ∫ z, f i z ∂cells m d u
  have mF i : Measurable (F i) := ((hf i).stronglyMeasurable.integral_kernel
    (κ := cells m d)).measurable
  have bF (i) (u) : ‖F i u‖ ≤ 1 := by
    simpa using norm_integral_le_of_norm_le_const (μ := cells m d u) (ae_of_all _ (bf i))
  have eq (i : I) : ∀ᵐ y ∂γ.toMeasure, project m V (f i) (y i) = F i (d (y i)) := by
    have hy : MeasurePreserving (fun y : I → K => y i) γ.toMeasure m :=
      ⟨measurable_pi_apply _,hs i⟩
    have hm : BM (f i) := ⟨hf i,1,zero_le_one,bf i⟩
    exact hy.quasiMeasurePreserving.ae_eq_comp ((project_ae V (hf i) (bf i)).trans
      ((hd.condExp hm.int).symm.trans (cells.expect md hm).symm))
  have bg : BM (fun q : I → ℕ → Bool => ∏ i ∈ t, F i (q i)) := by
    refine ⟨t.measurable_prod (fun i _ => (mF i).comp (measurable_pi_apply _)),
      1,zero_le_one,fun q => ?_⟩
    rw [norm_prod]
    exact prod_le_one (fun _ _ => norm_nonneg _) fun i _ => bF i _
  have bh : BM (fun y : I → K => ∏ i ∈ t, f i (y i)) := by
    refine ⟨t.measurable_prod (fun i _ => (hf i).comp (measurable_pi_apply _)),
      1,zero_le_one,fun q => ?_⟩
    rw [norm_prod]
    exact prod_le_one (fun _ _ => norm_nonneg _) fun i _ => bf i _
  apply cells.test mp bg bh
  intro a ha
  refine (H.restricted hs hd mp link ht ne hf bf a ha).trans (integral_congr_ae ?_)
  filter_upwards [ae_restrict_of_ae (ae_all_iff.mpr eq)] with y hy
  exact prod_congr rfl fun i _ => hy i

end Products

section Retain
variable {I K ι : Type} [Fintype I] [MeasurableSpace K]
  {θ : ProbabilityMeasure (I → K)} {s : Finset I} {m : Measure K}
  {V : ι → Equiv.Perm K}

omit [Fintype I] in
theorem properProjections_keep
    (h : ∀ t : Finset I, t ⊂ s → ∀ f : I → K → ℂ, (∀ i, Measurable (f i)) →
      (∀ i y, ‖f i y‖ ≤ 1) →
      (∫ y, ∏ i ∈ t, f i (y i) ∂θ.toMeasure) =
      ∫ y, ∏ i ∈ t, project m V (f i) (y i) ∂θ.toMeasure) :
    ProperProjections (keep s θ) m V := by
  intro t ht f hf bf
  let e : s ↪ I := ⟨Subtype.val,Subtype.val_injective⟩
  let F (i : I) : K → ℂ := if hi : i ∈ s then f ⟨i,hi⟩ else 0
  have hF (i) : Measurable (F i) := by
    unfold F
    split
    · exact hf _
    · exact measurable_const
  have bF (i) (y) : ‖F i y‖ ≤ 1 := by
    unfold F
    split
    · exact bf _ _
    · simp
  have sub : t.map e ⊂ s := by
    refine ssubset_iff_of_subset (show t.map e ⊆ s from ?_) |>.mpr ?_
    · intro i hi
      obtain ⟨j,_,rfl⟩ := mem_map.mp hi
      exact j.property
    · have miss : ∃ i, i ∉ t := by
        by_contra! h
        exact ht (eq_univ_of_forall h)
      obtain ⟨i,hi⟩ := miss
      exact ⟨i.val,i.property,fun h' => hi ((mem_map' e).mp h')⟩
  have pull (v : I → K → ℂ) (mv : ∀ i, Measurable (v i)) :
      (∫ y, ∏ i ∈ t, v (e i) (y i) ∂(keep s θ).toMeasure) =
      ∫ y, ∏ i ∈ t.map e, v i (y i) ∂θ.toMeasure := by
    have hm : Measurable (fun y : I → K => fun i : s => y i.val) :=
      measurable_pi_lambda _ fun _ => measurable_pi_apply _
    have mp : Measurable (fun y : s → K => ∏ i ∈ t, v (e i) (y i)) :=
      t.measurable_prod fun i _ => (mv _).comp (measurable_pi_apply _)
    rw [keep,ProbabilityMeasure.toMeasure_map,integral_map hm.aemeasurable mp.aestronglyMeasurable]
    simp only [prod_map,e]
    rfl
  have eq (i : s) : F (e i) = f i := dif_pos i.property
  have H := (pull F hF).trans ((h _ sub F hF bF).trans
    (pull (fun i => project m V (F i)) (fun i => project_meas _ V _)).symm)
  simpa only [eq] using H

end Retain
end Dynamics.JointRotation.Join
