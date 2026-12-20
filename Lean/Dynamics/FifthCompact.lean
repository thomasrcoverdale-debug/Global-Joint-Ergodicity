import Dynamics.FifthOrbit

/-! # The field of relatively compact observables -/
noncomputable section
open MeasureTheory Filter Topology Finset
open scoped Classical
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Relative
variable {Ω : Type} {Q : MeasurableSpace Ω} {m : MeasurableSpace Ω}
  {μ : Measure Ω} {T : ℕ → Ω → Ω} {f g : Ω → ℝ}

theorem int_time (ht : ∀ n, MeasurePreserving (T n) μ μ) (hi : Integrable f μ)
    (n) : Integrable (f ∘ T n) μ :=
  Integrable.comp_measurable (by rw [(ht n).map_eq]; exact hi) (ht n).measurable

theorem Approx.closed (hq : Q ≤ m) (ht : ∀ n, MeasurePreserving (T n) μ μ)
    (hi : Integrable f μ) (h : ℕ → Ω → ℝ) (ih : ∀ k, Integrable (h k) μ)
    (ah : ∀ k, Approx μ Q (fun n => h k ∘ T n))
    (lim : Tendsto (fun k => ∫ x, ‖f x - h k x‖ ∂μ) atTop (𝓝 0)) :
    Approx μ Q (fun n => f ∘ T n) := by
  apply Approx.limit hq (int_time ht hi)
  intro ε he
  obtain ⟨k,hk⟩ := (lim.eventually (gt_mem_nhds he)).exists
  refine ⟨_,ah k,int_time ht (ih k),fun n => ?_⟩
  have eq := integral_map (ht n).measurable.aemeasurable (f := fun x => ‖f x - h k x‖)
    (by rw [(ht n).map_eq]; exact (hi.sub (ih k)).norm.aestronglyMeasurable)
  rw [(ht n).map_eq] at eq
  exact eq.ge.trans hk.le

variable [IsFiniteMeasure μ]

theorem Approx.const (μ : Measure Ω) [IsFiniteMeasure μ] (Q : MeasurableSpace Ω)
    (r : ℝ) : Approx μ Q (fun _ _ => r) := by
  intro ε he
  exact ⟨1,fun _ _ => r,fun _ _ => 0,fun _ => measurable_const,fun _ => integrable_const r,
    fun _ => measurable_const,fun _ => by simpa using he.le⟩

omit [IsFiniteMeasure μ] in
theorem Approx.sub {u v : ℕ → Ω → ℝ}
    (hu : Approx μ Q u) (hv : Approx μ Q v) (hq : Q ≤ m)
    (iu : ∀ n, Integrable (u n) μ) (iv : ∀ n, Integrable (v n) μ) :
    Approx μ Q (u - v) :=
  hu.binary hv hq iu iv (· - ·) (measurable_fst.sub measurable_snd)
    (fun {_ _} hg hh => hg.sub hh) fun a b c d => by
      rw [sub_sub_sub_comm]
      exact norm_sub_le _ _

omit [IsFiniteMeasure μ] in
theorem Approx.max {u v : ℕ → Ω → ℝ}
    (hu : Approx μ Q u) (hv : Approx μ Q v) (hq : Q ≤ m)
    (iu : ∀ n, Integrable (u n) μ) (iv : ∀ n, Integrable (v n) μ) :
    Approx μ Q (fun n x => max (u n x) (v n x)) := by
  refine hu.binary hv hq iu iv Max.max (measurable_fst.max measurable_snd)
    (fun {_ _} hg hh => hg.sup hh) fun a b c d => ?_
  simp only [Real.norm_eq_abs]
  exact (abs_max_sub_max_le_max _ _ _ _).trans
    (max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _)))

def nearEvents (μ : @Measure Ω m) (Q : MeasurableSpace Ω) (T : ℕ → Ω → Ω) (s : Set Ω) : Prop :=
  MeasurableSet[m] s ∧ Approx μ Q (fun n => s.indicator (fun _ => (1:ℝ)) ∘ T n)

theorem nearEvents.empty : nearEvents μ Q T ∅ := by
  refine ⟨MeasurableSet.empty,?_⟩
  simpa [Function.comp_def] using Approx.const μ Q 0

theorem nearEvents.compl {s : Set Ω} (hs : nearEvents μ Q T s) (hq : Q ≤ m)
    (ht : ∀ n, MeasurePreserving (T n) μ μ) : nearEvents μ Q T sᶜ := by
  refine ⟨hs.1.compl,?_⟩
  have eq : (fun n => sᶜ.indicator (fun _ => (1:ℝ)) ∘ T n) =
      (fun (_ : ℕ) (_ : Ω) => (1:ℝ)) - (fun n => s.indicator (fun _ => (1:ℝ)) ∘ T n) := by
    funext n x
    by_cases hx : T n x ∈ s <;> simp [Set.indicator,hx]
  rw [eq]
  exact (Approx.const μ Q 1).sub hs.2 hq (fun _ => integrable_const _)
    (int_time ht ((integrable_const _).indicator hs.1))

theorem nearEvents.union {s t : Set Ω} (hs : nearEvents μ Q T s)
    (hg : nearEvents μ Q T t) (hq : Q ≤ m) (ht : ∀ n, MeasurePreserving (T n) μ μ) :
    nearEvents μ Q T (s ∪ t) := by
  refine ⟨hs.1.union hg.1,?_⟩
  have eq : (fun n => (s ∪ t).indicator (fun _ => (1:ℝ)) ∘ T n) =
      (fun n x => max (s.indicator (fun _ => (1:ℝ)) (T n x))
        (t.indicator (fun _ => (1:ℝ)) (T n x))) := by
    funext n x
    by_cases hx : T n x ∈ s <;> by_cases hy : T n x ∈ t <;> simp [Set.indicator,hx,hy]
  rw [eq]
  exact hs.2.max hg.2 hq (int_time ht ((integrable_const _).indicator hs.1))
    (int_time ht ((integrable_const _).indicator hg.1))

theorem nearEvents.unions (hq : Q ≤ m) (ht : ∀ n, MeasurePreserving (T n) μ μ)
    (s : ℕ → Set Ω) (hs : ∀ i, nearEvents μ Q T (s i)) : nearEvents μ Q T (⋃ i, s i) := by
  have hu : MeasurableSet (⋃ i, s i) := MeasurableSet.iUnion fun i => (hs i).1
  have h (k : Finset ℕ) : nearEvents μ Q T (⋃ i ∈ k, s i) := by
    induction k using Finset.induction_on with
    | empty => simpa using (nearEvents.empty (μ := μ) (Q := Q) (T := T))
    | insert i k _ ih =>
      rw [Finset.set_biUnion_insert]
      exact (hs i).union ih hq ht
  let u := (⋃ i, s i).indicator (fun _ => (1:ℝ))
  let v := fun k => (⋃ i ∈ range k, s i).indicator (fun _ => (1:ℝ))
  have iu : Integrable u μ := (integrable_const _).indicator hu
  have iv (k) : Integrable (v k) μ := (integrable_const _).indicator (h (range k)).1
  refine ⟨hu,Approx.closed hq ht iu v iv (fun k => (h (range k)).2) ?_⟩
  have lim : ∀ᵐ x ∂μ, Tendsto (fun k => ‖u x - v k x‖) atTop (𝓝 (0:ℝ)) := by
    filter_upwards with x
    apply tendsto_const_nhds.congr'
    by_cases hx : x ∈ ⋃ i, s i
    · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hx
      filter_upwards [eventually_gt_atTop j] with n hn
      have hv : x ∈ ⋃ i ∈ range n, s i :=
        Set.mem_iUnion₂.mpr ⟨j,mem_range.mpr hn,hj⟩
      simp only [v,u,Set.indicator_of_mem hx,Set.indicator_of_mem hv,sub_self,norm_zero]
    · filter_upwards with n
      have hv : x ∉ ⋃ i ∈ range n, s i :=
        fun h' => hx (by obtain ⟨i,_,hi⟩ := Set.mem_iUnion₂.mp h'; exact Set.mem_iUnion.mpr ⟨i,hi⟩)
      simp only [v,u,Set.indicator_of_not_mem hx,Set.indicator_of_not_mem hv,sub_self,norm_zero]
  have bd (k) : ∀ᵐ x ∂μ, ‖‖u x - v k x‖‖ ≤ (1:ℝ) := by
    filter_upwards with x
    simp only [u,v,Set.indicator]
    split_ifs <;> norm_num
  simpa using tendsto_integral_of_dominated_convergence (μ := μ) (f := fun _ => (0:ℝ))
    (fun _ => (1:ℝ)) (fun k => (iu.sub (iv k)).norm.aestronglyMeasurable) (integrable_const _) bd lim

def compactField (hq : Q ≤ m) (ht : ∀ n, MeasurePreserving (T n) μ μ) : MeasurableSpace Ω where
  MeasurableSet' := nearEvents μ Q T
  measurableSet_empty := nearEvents.empty
  measurableSet_compl _ hs := nearEvents.compl hs hq ht
  measurableSet_iUnion := nearEvents.unions hq ht


theorem le_compactField (hq : Q ≤ m) (ht : ∀ n, MeasurePreserving (T n) μ μ)
    (h : ∀ n, Measurable[Q,Q] (T n)) : Q ≤ compactField hq ht := by
  intro s hs
  refine ⟨hq s hs,?_⟩
  intro ε he
  let a : ℕ → Ω → Fin 2 := fun n x => if T n x ∈ s then 1 else 0
  refine ⟨2,fun i _ => (i.val:ℝ),a,fun _ => measurable_const,fun _ => integrable_const _,
    fun n => Measurable.ite (h n hs) measurable_const measurable_const,fun n => ?_⟩
  have e (x) : (s.indicator (fun _ => (1:ℝ)) ∘ T n) x = ((a n x).val : ℝ) := by
    by_cases hx : T n x ∈ s <;> simp [Set.indicator,a,hx]
  simp only [e,sub_self,norm_zero,integral_zero]
  exact he.le

theorem compact_compactField (hq : Q ≤ m) (ht : ∀ n, MeasurePreserving (T n) μ μ) :
    CompactOver μ T Q (compactField hq ht) := by
  intro s hs ε he
  change nearEvents μ Q T s at hs
  obtain ⟨d,w,a,mw,iw,ma,err⟩ := hs.2 ε he
  let c (t : ℝ) := min 1 (max 0 t)
  have bd (t) : ‖c t‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (le_min zero_le_one (le_max_left _ _))]
    exact min_le_left _ _
  have mc : Measurable c := measurable_const.min (measurable_const.max measurable_id)
  let A := fun n j => {x | a n x = j}.indicator (fun _ => (1:ℝ))
  let W := fun j => c ∘ w j
  refine ⟨d,W,A,fun j => MemLp.of_bound (mc.comp (mw j)).aestronglyMeasurable 1
    (ae_of_all _ fun _ => bd _),fun n j => (measurable_const.indicator
      (ma n (measurableSet_singleton j))).stronglyMeasurable,?_,fun n => ?_⟩
  · intro n j
    filter_upwards with x
    simp only [A,Set.indicator]
    split_ifs <;> simp
  have eq (x) : ∑ j, A n j x * W j x = c (w (a n x) x) := by
    rw [Finset.sum_eq_single (a n x)]
    · simp [A,W]
    · intro i _ hi; simp [A,hi.symm]
    · simp
  have lip (b z : ℝ) : ‖c b - c z‖ ≤ ‖b-z‖ := by
    simp only [c,Real.norm_eq_abs]
    exact (abs_min_sub_min_le_max _ _ _ _).trans
      (max_le (by simp) ((abs_max_sub_max_le_max _ _ _ _).trans (by simp)))
  refine le_trans (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    (((int_time ht ((integrable_const _).indicator hs.1) n).sub
      (menu_int ((ma n).mono hq le_rfl) iw)).norm) ?_) (err n)
  filter_upwards with x
  rw [eq]
  have e : c (s.indicator (fun _ => (1:ℝ)) (T n x)) =
      s.indicator (fun _ => (1:ℝ)) (T n x) := by
    by_cases h : T n x ∈ s <;> simp [c,h]
  exact (congrArg (fun t => ‖t - c (w (a n x) x)‖) e.symm).le.trans (lip _ _)

end Dynamics.JointRotation.Join.Saturation.Inverse.Relative

