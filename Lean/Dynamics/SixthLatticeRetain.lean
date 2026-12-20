import Dynamics.SixthLattice

/-! # Extracting one fixed obstruction directly from the selected layouts
No assumptions on a Fourier transform or absolute continuity of the sampling
laws are used. The label relation may have a fixed anchor. -/
noncomputable section
open MeasureTheory Filter Topology Finset
open scoped Classical
namespace Dynamics.Joint.Strip
open Dynamics.JointRotation Labels
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 1024

variable {X J U : Type} [Countable X] [Fintype J] [MeasurableSpace U]
    {μ : Measure U} [IsProbabilityMeasure μ] {ρ : ℕ → X → ℝ} {time : X → J → ℤ}

def frequent_set (ρ : ℕ → X → ℝ) (E : X → Set U) : Set U :=
  {u | Tendsto (fun n => mean (ρ n) (fun x => (E x).indicator (fun _ => (1:ℝ)) u))
    atTop (𝓝 0)}ᶜ

theorem frequent_set_pos (law : ∀ n, prob (ρ n))
    (E : X → Set U) (me : ∀ x, MeasurableSet (E x))
    (pos : Positive (fun n => mean (ρ n) (fun x => μ.real (E x)))) :
    MeasurableSet (frequent_set ρ E) ∧ 0 < μ (frequent_set ρ E) := by
  let p := fun (u : U) (x : X) => (E x).indicator (fun _ => (1:ℝ)) u
  have hp u x : p u x ∈ Set.Icc (0:ℝ) 1 := by
    by_cases h : u ∈ E x <;> simp [p,h]
  have ex n := rotation_exchange (ν := μ) (law n) p hp
    (fun x => (measurable_const.indicator (me x)).aestronglyMeasurable)
  have avg : Positive (fun n => ∫ u, mean (ρ n) (p u) ∂μ) := by
    refine pos.mono fun n => le_of_eq ((congrArg (mean (ρ n)) ?_).trans (ex n).2)
    funext x
    simp only [p]
    rw [integral_indicator (me x)]
    simp
  constructor
  · apply MeasurableSet.compl
    apply measurableSet_tendsto
    intro n
    let f := fun (s : Finset X) (u : U) => ∑ x ∈ s, ρ n x * p u x
    have mf s : Measurable (f s) := Finset.measurable_sum _ fun x _ =>
      measurable_const.mul (measurable_const.indicator (me x))
    exact measurable_of_tendsto_metrizable' atTop mf
      (tendsto_pi_nhds.mpr fun u => (weighted (law n) (hp u)).1.hasSum)
  apply pos_iff_ne_zero.mpr
  intro h
  have hg : ∀ᵐ u ∂μ, u ∉ frequent_set ρ E := by simpa [ae_iff] using h
  obtain ⟨u,hu,hpos⟩ := fixed_fiber (fun n u => mean (ρ n) (p u))
    (fun n => (ex n).1) (fun n u => (weighted (law n) (hp u)).2) _ hg avg
  exact hpos.not_zero (not_not.mp hu)

theorem frequent_sample (law : ∀ n, prob (ρ n)) (D : Setting J U)
    (geo : D.LocalGeometry μ) (mark : D.Analytic μ)
    (E : X → Set U) (Z : Set U) (pZ : 0 < μ Z)
    (sub : Z ⊆ frequent_set ρ E)
    (sample : ∀ x, ∀ᵐ u ∂μ, u ∈ E x → D.Sample u (time x)) :
    Obstruction time ρ := by
  obtain ⟨B,_,color,good⟩ := D.local_colors μ time geo mark
  let p := fun (u : U) (x : X) => (E x).indicator (fun _ => (1:ℝ)) u
  have hp u x : p u x ∈ Set.Icc (0:ℝ) 1 := by
    by_cases h : u ∈ E x <;> simp [p,h]
  have choose_point {P : U → Prop} (hg : ∀ᵐ u ∂μ, P u) : ∃ u, P u ∧ u ∈ Z := by
    by_contra! h
    apply pZ.ne'
    suffices hn : ∀ᵐ u ∂μ, u ∉ Z by simpa [ae_iff] using hn
    filter_upwards [hg] with u hu
    exact h u hu
  obtain ⟨u,⟨hu,he⟩,hz⟩ := choose_point (good.and (ae_all_iff.mpr sample))
  have hpos : Positive (fun n => mean (ρ n) (p u)) := by
    by_contra hn
    exact sub hz (not_positive hn fun n => (weighted (law n) (hp u)).2.1)
  let f := fun (a : B) (x : X) => if color x = a then p u x else 0
  have bf a x : f a x ∈ Set.Icc (0:ℝ) 1 := by
    by_cases h : color x = a <;> simp [f,h,hp u x]
  have sumpos : Positive (fun n => ∑ a, mean (ρ n) (f a)) := by
    refine hpos.mono fun n => le_of_eq ?_
    have hs (a : B) (_ : a ∈ univ) := (weighted (law n) (bf a)).1
    unfold mean
    rw [← Summable.tsum_finsetSum hs]
    simp [f,← Finset.mul_sum]
  obtain ⟨a,ha⟩ := fixed_choice (fun a n => mean (ρ n) (f a))
    (fun a n => (weighted (law n) (bf a)).2.1) sumpos
  apply local_to_fixed law (f a) (bf a) _ ha
  apply RotationData.transported
  apply hu a
  · by_contra h
    have zero : f a = fun _ => 0 := by
      ext x
      exact le_antisymm (not_lt.mp (fun hx => h ⟨x,hx⟩)) (bf a x).1
    apply ha.not_zero
    simp [zero,mean,tendsto_const_nhds]
  · intro x hx
    change 0 < f a x at hx
    by_cases hc : color x = a
    · refine ⟨hc,he x ?_⟩
      by_contra hn
      simp [f,hc,p,hn] at hx
    · simp [f,hc] at hx


private def omitted6 (P : ℕ → Set U) (n : ℕ) : Set U :=
  (⋃ i, P i) \ (⋃ i : Fin n, P i.val)

private theorem omitted6_meas {P : ℕ → Set U} (m : ∀ i, MeasurableSet (P i)) (n : ℕ) :
    MeasurableSet (omitted6 P n) := (MeasurableSet.iUnion m).diff
      (MeasurableSet.iUnion fun i : Fin n => m i.val)

private theorem omitted6_limit {P : ℕ → Set U} (m : ∀ i, MeasurableSet (P i)) :
    Tendsto (fun n => μ.real (omitted6 P n)) atTop (𝓝 0) := by
  have anti : Antitone (omitted6 P) := by
    intro n k h u hu
    refine ⟨hu.1,fun hn => hu.2 ?_⟩
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hn
    exact Set.mem_iUnion.mpr ⟨⟨i.val,i.isLt.trans_le h⟩,hi⟩
  have zero : (⋂ n, omitted6 P n) = ∅ := by
    refine Set.eq_empty_of_forall_not_mem fun u hu => ?_
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp hu 0).1
    exact (Set.mem_iInter.mp hu (i+1)).2 (Set.mem_iUnion.mpr ⟨⟨i,by omega⟩,hi⟩)
  have lim := tendsto_measure_iInter_atTop (μ := μ) (fun n =>
    (omitted6_meas m n).nullMeasurableSet) anti ⟨0,measure_ne_top _ _⟩
  rw [zero,measure_empty] at lim
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim



omit [Countable X] in
/-- A positive tensor return supported on countable local patches, with
analytic input for one slot, suffices for the full fixed relation. -/
theorem retained_layout (law : ∀ n, prob (ρ n)) (H : X → ℂ)
    (pos : Positive (fun n => mean (ρ n) (fun x => ‖H x‖)))
    (E : X → Set U) (P : J → ℕ → Set U) (T : X → J → U → U)
    (C : ℝ)
    (hC : 0 < C) (bound : ∀ x, ‖H x‖ ≤ C * μ.real (E x))
    (mE : ∀ x, MeasurableSet (E x)) (mP : ∀ j i, MeasurableSet (P j i))
    (mp : ∀ x j, MeasurePreserving (T x j) μ μ)
    (cov : ∀ x, ∀ᵐ u ∂μ, u ∈ E x → ∀ j, T x j u ∈ ⋃ i, P j i)
    :
    ∃ (a : J → ℕ) (E' : X → Set U), (∀ t, MeasurableSet (E' t)) ∧
      (∀ t u, u ∈ E' t → u ∈ E t ∧ ∀ j, T t j u ∈ P j (a j)) ∧
      Positive (fun n => mean (ρ n) (fun t => μ.real (E' t))) := by
  obtain ⟨δ,hδ,freq⟩ := pos
  let ε := δ/2
  have hε : 0 < ε := half_pos hδ
  have lim : Tendsto (fun n => ∑ j, μ.real (omitted6 (P j) n)) atTop (𝓝 0) := by
    simpa using tendsto_finset_sum Finset.univ (fun j _ => omitted6_limit (μ := μ) (mP j))
  obtain ⟨N,hN⟩ := (lim.eventually (gt_mem_nhds (div_pos hε hC))).exists
  let piece (a : J → Fin N) (x : X) :=
    E x ∩ (⋂ j, T x j ⁻¹' P j (a j).val)

  have pm (a x) : MeasurableSet (piece a x) :=
    (mE x).inter (MeasurableSet.iInter fun j => (mp x j).measurable (mP j _))
  have est (x) : ‖H x‖ ≤ ε + C * ∑ a, μ.real (piece a x) := by
    let miss (j : J) := T x j ⁻¹' omitted6 (P j) N
    have sub : E x ≤ᵐ[μ] ((⋃ j, miss j) ∪ (⋃ a, piece a x) : Set U) := by
      filter_upwards [cov x] with u hu
      intro hux
      by_cases bad : u ∈ ⋃ j, miss j
      · exact Or.inl bad
      refine Or.inr ?_
      have choose_one (j : J) : ∃ i : Fin N, T x j u ∈ P j i.val := by
        refine Set.mem_iUnion.mp (show T x j u ∈ ⋃ i : Fin N, P j i.val from ?_)
        by_contra hm
        exact bad (Set.mem_iUnion.mpr ⟨j,hu hux j,hm⟩)
      choose a ha using choose_one
      exact Set.mem_iUnion.mpr ⟨a,hux,Set.mem_iInter.mpr ha⟩
    have loss : μ.real (E x) ≤ (∑ j, μ.real (omitted6 (P j) N)) + ∑ a, μ.real (piece a x) := by
      have eq j : μ.real (miss j) = μ.real (omitted6 (P j) N) :=
        (mp x j).measureReal_preimage (omitted6_meas (mP j) N).nullMeasurableSet
      refine (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae sub)).trans ?_
      refine (measureReal_union_le _ _).trans (add_le_add ?_ (measureReal_iUnion_fintype_le _))
      simpa only [eq] using measureReal_iUnion_fintype_le (μ := μ) miss
    apply (bound x).trans
    apply (mul_le_mul_of_nonneg_left loss hC.le).trans
    rw [mul_add]
    exact add_le_add_right ((lt_div_iff₀' hC).mp hN).le _

  let p := fun a (u : U) x => (piece a x).indicator (fun _ => (1:ℝ)) u
  have bp a u x : p a u x ∈ Set.Icc (0:ℝ) 1 := by
    by_cases h : u ∈ piece a x <;> simp [p,h]
  have eq (a x) : (∫ u, p a u x ∂μ) = μ.real (piece a x) := by
    unfold p
    rw [integral_indicator (pm a x)]
    simp
  have pos' : Positive (fun n => ∑ a, mean (ρ n) (fun x => μ.real (piece a x))) := by
    refine ⟨ε/C,div_pos hε hC,freq.mono fun n hn => ?_⟩
    have le : ∀ x, ‖H x‖ ≤ ε + C * ∑ a, ∫ u, p a u x ∂μ := by
      simp_rw [eq]
      exact est
    have ha := hn.trans (Join.score_estimate (law n) p bp le)
    rw [rotation_sum (ν := μ) (law n) p bp] at ha
    simp_rw [eq] at ha
    rw [div_le_iff₀ hC,mul_comm _ C]
    unfold ε at *
    linarith
  obtain ⟨a,ha⟩ := fixed_choice (fun a n => mean (ρ n) (fun x => μ.real (piece a x)))
    (fun _ n => tsum_nonneg fun x => mul_nonneg ((law n).1 x) measureReal_nonneg) pos'
  exact ⟨fun j => (a j).val,piece a,pm a,fun _ _ h => ⟨h.1,Set.mem_iInter.mp h.2⟩,ha⟩

end Dynamics.Joint.Strip
