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

/-- A single sample event without preassigned shifts or strip restrictions
gives one relation for the original layout laws. -/
theorem positive_sample (law : ∀ n, prob (ρ n)) (D : Setting J U)
    (geo : D.LocalGeometry μ) (mark : D.Analytic μ)
    (E : X → Set U) (me : ∀ x, MeasurableSet (E x))
    (sample : ∀ x, ∀ᵐ u ∂μ, u ∈ E x → D.Sample u (time x))
    (pos : Positive (fun n => mean (ρ n) (fun x => μ.real (E x)))) :
    Obstruction time ρ := by
  obtain ⟨B,_,color,good⟩ := D.local_colors μ time geo mark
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
  obtain ⟨u,⟨hu,he⟩,hpos⟩ := fixed_fiber (fun n u => mean (ρ n) (p u))
    (fun n => (ex n).1) (fun n u => (weighted (law n) (hp u)).2)
    _ (good.and (ae_all_iff.mpr sample)) avg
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


private def omitted (P : ℕ → Set U) (n : ℕ) : Set U :=
  (⋃ i, P i) \ (⋃ i : Fin n, P i.val)

private theorem omitted_meas {P : ℕ → Set U} (m : ∀ i, MeasurableSet (P i)) (n : ℕ) :
    MeasurableSet (omitted P n) := (MeasurableSet.iUnion m).diff
      (MeasurableSet.iUnion fun i : Fin n => m i.val)

private theorem omitted_limit {P : ℕ → Set U} (m : ∀ i, MeasurableSet (P i)) :
    Tendsto (fun n => μ.real (omitted P n)) atTop (𝓝 0) := by
  have anti : Antitone (omitted P) := by
    intro n k h u hu
    refine ⟨hu.1,fun hn => hu.2 ?_⟩
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hn
    exact Set.mem_iUnion.mpr ⟨⟨i.val,i.isLt.trans_le h⟩,hi⟩
  have zero : (⋂ n, omitted P n) = ∅ := by
    refine Set.eq_empty_of_forall_not_mem fun u hu => ?_
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp hu 0).1
    exact (Set.mem_iInter.mp hu (i+1)).2 (Set.mem_iUnion.mpr ⟨⟨i,by omega⟩,hi⟩)
  have lim := tendsto_measure_iInter_atTop (μ := μ) (fun n =>
    (omitted_meas m n).nullMeasurableSet) anti ⟨0,measure_ne_top _ _⟩
  rw [zero,measure_empty] at lim
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim



/-- A positive tensor return supported on countable local patches, with
analytic input for one slot, suffices for the full fixed relation. -/
theorem positive_pieces (law : ∀ n, prob (ρ n)) (H : X → ℂ)
    (pos : Positive (fun n => mean (ρ n) (fun x => ‖H x‖)))
    (E : X → Set U) (P : J → ℕ → Set U) (T : X → J → U → U)
    (D : (J → ℕ) → Setting J U) (C : ℝ)
    (hC : 0 < C) (bound : ∀ x, ‖H x‖ ≤ C * μ.real (E x))
    (mE : ∀ x, MeasurableSet (E x)) (mP : ∀ j i, MeasurableSet (P j i))
    (mp : ∀ x j, MeasurePreserving (T x j) μ μ)
    (cov : ∀ x, ∀ᵐ u ∂μ, u ∈ E x → ∀ j, T x j u ∈ ⋃ i, P j i)
    (geo : ∀ a, (D a).LocalGeometry μ) (mark : ∀ a, (D a).Analytic μ)
    (sample : ∀ a x, ∀ᵐ u ∂μ, u ∈ E x → (∀ j, T x j u ∈ P j (a j)) →
      (D a).Sample u (time x)) :
    FixedRelation time ρ := by
  obtain ⟨δ,hδ,freq⟩ := pos
  let ε := δ/2
  have hε : 0 < ε := half_pos hδ
  have lim : Tendsto (fun n => ∑ j, μ.real (omitted (P j) n)) atTop (𝓝 0) := by
    simpa using tendsto_finset_sum Finset.univ (fun j _ => omitted_limit (μ := μ) (mP j))
  obtain ⟨N,hN⟩ := (lim.eventually (gt_mem_nhds (div_pos hε hC))).exists
  let piece (a : J → Fin N) (x : X) :=
    E x ∩ (⋂ j, T x j ⁻¹' P j (a j).val)

  have pm (a x) : MeasurableSet (piece a x) :=
    (mE x).inter (MeasurableSet.iInter fun j => (mp x j).measurable (mP j _))
  have est (x) : ‖H x‖ ≤ ε + C * ∑ a, μ.real (piece a x) := by
    let miss (j : J) := T x j ⁻¹' omitted (P j) N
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
    have loss : μ.real (E x) ≤ (∑ j, μ.real (omitted (P j) N)) + ∑ a, μ.real (piece a x) := by
      have eq j : μ.real (miss j) = μ.real (omitted (P j) N) :=
        (mp x j).measureReal_preimage (omitted_meas (mP j) N).nullMeasurableSet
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
  refine (positive_sample law (D (fun j => (a j).val)) (geo _) (mark _) (piece a)
    (pm a) ?_ ha).fixed_relation law
  intro x
  filter_upwards [sample (fun j => (a j).val) x] with u hu hx
  exact hu hx.1 (Set.mem_iInter.mp hx.2)

end Dynamics.Joint.Strip
