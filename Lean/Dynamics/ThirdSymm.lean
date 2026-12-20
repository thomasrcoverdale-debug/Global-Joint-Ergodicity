import Dynamics.JoinCenter
import Dynamics.JoinKron
import Mathlib.Data.Finset.Sum

/-!
# Symmetric minimal obstructions

The two time layouts have the same law and are sampled independently.
If a centered mixed moment survives, the mean square survives on
each nonempty side. Doubling the smaller side therefore preserves
minimal cardinality and gives a symmetric support.
-/

open Filter MeasureTheory Topology Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation.Join

variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ} {s : Finset (Slots ι)}
  {f g : ι → X → ℂ}

omit [MeasurableSpace X] in
private theorem tensor_majorant {B : ι → ℝ} (hb : ∀ i x, ‖f i x‖ ≤ B i)
    (m : Times ι) (x : X) : ‖tensor U f m x‖ ≤ ∏ i, B i := by
  rw [tensor,norm_prod]
  exact prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hb _ _)

/-- Factor the expectation over the two independent layout coordinates.
The two tuples may have different finite bounds. -/
theorem sample_sides (hu : ∀ i, Pres μ (U i)) (hl : ∀ n, Law (ρ n))
    (hf : ∀ i, BM (f i)) (hg : ∀ i, BM (g i)) (n : ℕ) :
    sample μ U ρ univ (Sum.elim f g) n =
      ∫ x, average (ρ n) U f x * average (ρ n) U g x ∂μ := by
  have hv : ∀ j, BM (Sum.elim f g j) := by rintro (i|i); exact hf i; exact hg i
  choose B _ hb using fun j => (hv j).2
  have eq (p : PairTimes ι) (x : X) :
      row U univ (Sum.elim f g) p x = tensor U f p.1 x * tensor U g p.2 x := by
    simp only [row,Fintype.prod_sum_type,Sum.elim_inl,Sum.elim_inr,graph,useMap,slot,tensor]
  refine (exchange (μ := μ) (double_prob (q := ρ n) (hl n))
    (row U univ (Sum.elim f g)) (fun p => (row_bm hu _ hv p).1) (row_bound univ hb)).trans ?_
  refine integral_congr_ae (ae_of_all μ fun x => ?_)
  simp only [eq]
  choose C _ hc using fun i => (hf i).2
  choose D _ hd using fun i => (hg i).2
  exact product_expect (q := ρ n) (hl n) (f := fun m => tensor U f m x)
    (g := fun m => tensor U g m x) (fun m => tensor_majorant hc m x)
    (fun m => tensor_majorant hd m x)

omit [IsProbabilityMeasure μ] in
private theorem sample_padded (μ : Measure X) (U : ι → Equiv.Perm X)
    (ρ : ℕ → Times ι → ℝ) (s : Finset (Slots ι)) (v : Tests ι X) :
    sample μ U ρ univ (padded s v) = sample μ U ρ s v := by
  funext n
  apply congrArg (expect (twice (ρ n)))
  funext p
  simp only [values,pad_row]

/-- One centered average goes to zero in mean square if its symmetric
set of slots has product limit. -/
theorem Independent.side_square {a : Finset ι} (ind : Independent μ U ρ atTop (a.disjSum a))
    (hu : ∀ i, Pres μ (U i)) (hl : ∀ n, Law (ρ n))
    (hf : ∀ i, BM (f i)) (off : ∀ i ∉ a, ∀ x, f i x = 1)
    (hz : ∃ i ∈ a, (∫ x, f i x ∂μ) = 0) :
    Tendsto (fun n => ∫ x, ‖average (ρ n) U f x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  obtain ⟨i,hi,zero⟩ := hz
  have ne : product μ (a.disjSum a) (split f f) = 0 :=
    prod_eq_zero (show Sum.inl i ∈ a.disjSum a from inl_mem_disjSum.mpr hi) zero
  have pad : padded (a.disjSum a) (split f f) = split f f := by
    funext j x
    cases j with
    | inl k => by_cases hk : k ∈ a <;> simp [padded,split,hk,off]
    | inr k => by_cases hk : k ∈ a <;> simp [padded,split,hk,off]
  have h := ind (split f f) (split_bm hf hf)
  rw [ne,← sample_padded μ U ρ, pad] at h
  let g := fun j x => conj (f j x)
  have hg (j) : BM (g j) := split_bm hf hf (Sum.inr j)
  have sq (n : ℕ) : sample μ U ρ univ (split f f) n =
      ((∫ x, ‖average (ρ n) U f x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    refine (sample_sides hu hl hf hg n).trans ?_
    refine Eq.trans ?_ (integral_ofReal (𝕜 := ℂ) (μ := μ)
      (f := fun x => ‖average (ρ n) U f x‖ ^ 2))
    refine integral_congr_ae (ae_of_all μ fun x => ?_)
    have hc : average (ρ n) U g x = conj (average (ρ n) U f x) := by
      simp only [average,g,Complex.conj_tsum,map_prod,map_mul,Complex.conj_ofReal]
    dsimp only
    rw [hc,Complex.mul_conj,Complex.normSq_eq_norm_sq]
    rfl
  have hreal := (Complex.continuous_re.tendsto _).comp h
  exact hreal.congr fun n => by simp only [Function.comp_apply,sq,Complex.ofReal_re]

/-- Decay persists after multiplying the centered average by any other
bounded tuple average at the same index. -/
theorem Independent.mixed_zero {a : Finset ι} (ind : Independent μ U ρ atTop (a.disjSum a))
    (hu : ∀ i, Pres μ (U i)) (hl : ∀ n, Law (ρ n))
    (hf : ∀ i, BM (f i)) (off : ∀ i ∉ a, ∀ x, f i x = 1)
    (hz : ∃ i ∈ a, (∫ x, f i x ∂μ) = 0) (hg : ∀ i, BM (g i)) :
    Tendsto (fun n => ∫ x, average (ρ n) U f x * average (ρ n) U g x ∂μ)
      atTop (𝓝 0) := by
  have sq := ind.side_square hu hl hf off hz
  have first : Tendsto (fun n => ∫ x, ‖average (ρ n) U f x‖ ∂μ) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [sq.eventually (gt_mem_nhds (sq_pos_of_pos hε))] with n hn
    have lt := (first_second (μ := μ) _ ((hl n).bm hu hf)).trans_lt hn
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    nlinarith
  choose B _ hb using fun i => (hg i).2
  have lim := first.mul_const (∏ i, B i)
  rw [zero_mul] at lim
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ lim
  intro n
  rw [← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans ?_
  apply integral_mono_of_nonneg (ae_of_all μ fun _ => norm_nonneg _)
    (((hl n).bm hu hf).int.norm.mul_const _)
  refine ae_of_all μ fun x => ?_
  dsimp only
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((hl n).sum_bound hb U x).2 (norm_nonneg _)

/-- If both sides of a minimal obstruction occur, each of their
symmetric doubles is an obstruction in its own right. -/
theorem Minimal.bad_doubles {u : Ultrafilter ℕ} (h : Minimal μ U ρ u s)
    (hl : ∀ n, Law (ρ n)) (hu : ∀ i, Pres μ (U i))
    (left : s.toLeft.Nonempty) (right : s.toRight.Nonempty) :
    ¬ Independent μ U ρ atTop (s.toLeft.disjSum s.toLeft) ∧
    ¬ Independent μ U ρ atTop (s.toRight.disjSum s.toRight) := by
  obtain ⟨v,hv,hz,ne⟩ := h.centered hl hu
  let w := padded s v
  have hw (j) : BM (w j) := by
    change BM (fun x => w j x)
    by_cases hj : j ∈ s
    · simpa [w,padded,hj] using hv j
    have one : BM (fun _ : X => (1 : ℂ)) :=
      ⟨measurable_const,1,zero_le_one,fun _ => norm_one.le⟩
    simpa [w,padded,hj] using one
  let f (i : ι) := w (.inl i)
  let g (i : ι) := w (.inr i)
  have hf (i) : BM (f i) := hw (.inl i)
  have hg (i) : BM (g i) := hw (.inr i)
  have fail : ¬ Tendsto (fun n => ∫ x, average (ρ n) U f x * average (ρ n) U g x ∂μ)
      atTop (𝓝 0) := by
    intro lim
    have eq : Sum.elim f g = padded s v := by funext j; cases j <;> rfl
    apply ne
    apply Tendsto.limUnder_eq
    refine (lim.mono_left h.1).congr fun n => ?_
    rw [← sample_sides hu hl hf hg,eq,sample_padded]
  obtain ⟨i,hi⟩ := left
  obtain ⟨j,hj⟩ := right
  have li := mem_toLeft.mp hi
  have rj := mem_toRight.mp hj
  constructor
  · intro ind
    apply fail
    refine ind.mixed_zero hu hl hf ?_ ⟨i,hi,?_⟩ hg
    · intro k hk x
      simp [f,w,padded,mt mem_toLeft.mpr hk]
    · simp [f,w,padded,li,hz _ li]
  · intro ind
    apply fail
    have lim := ind.mixed_zero hu hl hg
      (fun k hk x => by simp [g,w,padded,mt mem_toRight.mpr hk])
      ⟨j,hj,by simp [g,w,padded,rj,hz _ rj]⟩ hf
    exact lim.congr fun _ => integral_congr_ae (ae_of_all μ fun _ => mul_comm _ _)

/-- Among all failing supports one of least size is contained in a single
layout or is the symmetric double of a set of indices. Independence of
all smaller supports holds along the entire original sequence. -/
theorem minimal_symmetric (hl : ∀ n, Law (ρ n)) (hu : ∀ i, Pres μ (U i))
    (hp : PairTests μ U ρ) (hf : ∀ i, BM (f i)) (bad : ¬ Doubled μ U ρ f) :
    ∃ (u : Ultrafilter ℕ) (s : Finset (Slots ι)), Minimal μ U ρ u s ∧
      (∀ t : Finset (Slots ι), t.card < s.card → Independent μ U ρ atTop t) ∧
      ((∀ j ∈ s, ∃ i, j = Sum.inl i) ∨ (∀ j ∈ s, ∃ i, j = Sum.inr i) ∨
        (∀ i, Sum.inl i ∈ s ↔ Sum.inr i ∈ s)) := by
  have fail : ¬ Independent μ U ρ atTop univ := fun h => bad (doubled_from_graph hl hu hf h)
  let F := univ.filter (fun t : Finset (Slots ι) => ¬ Independent μ U ρ atTop t)
  obtain ⟨s,hs,hmin⟩ := F.exists_min_image card ⟨univ,mem_filter.mpr ⟨mem_univ _,fail⟩⟩
  have select (t : Finset (Slots ι)) (ht : ¬ Independent μ U ρ atTop t)
      (size : t.card ≤ s.card) :
      ∃ u : Ultrafilter ℕ, Minimal μ U ρ u t ∧
        ∀ r : Finset (Slots ι), r.card < t.card → Independent μ U ρ atTop r := by
    have lower (r : Finset (Slots ι)) (lr : r.card < t.card) : Independent μ U ρ atTop r := by
      by_contra hr
      exact not_le.mpr (lr.trans_le size) (hmin _ (mem_filter.mpr ⟨mem_univ _,hr⟩))
    have big : 3 ≤ t.card := le_of_not_gt (fun lt => ht (small_independent hl hu hp lt))
    unfold Independent at ht
    push_neg at ht
    obtain ⟨v,hv,hnot⟩ := ht
    rw [tendsto_iff_ultrafilter] at hnot
    push_neg at hnot
    obtain ⟨u,hu',hn⟩ := hnot
    refine ⟨u,⟨hu',big,fun r hr => lower r (card_lt_card hr),v,hv,?_⟩,lower⟩
    intro he
    exact hn (he ▸ sampled_limit hl u t hv)
  obtain ⟨u,h,low⟩ := select s (mem_filter.mp hs).2 le_rfl
  rcases s.toLeft.eq_empty_or_nonempty with empty|left
  · refine ⟨u,s,h,low,Or.inr (Or.inl ?_)⟩
    rintro (i|i) hi
    · have h' := mem_toLeft.mpr hi
      simp [empty] at h'
    · exact ⟨_,rfl⟩
  rcases s.toRight.eq_empty_or_nonempty with empty|right
  · refine ⟨u,s,h,low,Or.inl ?_⟩
    rintro (i|i) hi
    · exact ⟨_,rfl⟩
    · have h' := mem_toRight.mpr hi
      simp [empty] at h'
  obtain ⟨hlf,hrt⟩ := h.bad_doubles hl hu left right
  have size : s.toLeft.card + s.toRight.card = s.card := card_toLeft_add_card_toRight
  obtain ⟨a,ha,le⟩ : ∃ a : Finset ι, ¬ Independent μ U ρ atTop (a.disjSum a) ∧
      (a.disjSum a).card ≤ s.card := by
    rcases le_total s.toLeft.card s.toRight.card with l|r
    · exact ⟨_,hlf,by rw [card_disjSum]; omega⟩
    · exact ⟨_,hrt,by rw [card_disjSum]; omega⟩
  obtain ⟨u',h',low'⟩ := select _ ha le
  exact ⟨u',a.disjSum a,h',low',Or.inr (Or.inr fun i => by simp)⟩

end Dynamics.JointRotation.Join
