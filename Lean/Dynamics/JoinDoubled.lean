import Dynamics.JoinGraph

/-! A nonzero doubled error forces failure on a tensor test on the graph.
The proof expands the covariance before taking any limits. -/

open Filter MeasureTheory Topology Finset
open scoped ComplexConjugate Classical
noncomputable section
namespace Dynamics.JointRotation.Join

variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}

def split (f g : ι → X → ℂ) : Tests ι X := Sum.elim f (fun i x => conj (g i x))

omit [Fintype ι] in
theorem split_bm {f g : ι → X → ℂ} (hf : ∀ i, BM (f i)) (hg : ∀ i, BM (g i)) :
    ∀ j, BM (split f g j) := by
  rintro (i|i)
  · exact hf _
  · obtain ⟨hm,C,hC,hb⟩ := hg i
    exact ⟨Complex.continuous_conj.measurable.comp hm,C,hC,
      fun x => by simpa [split] using hb x⟩

omit [MeasurableSpace X] in
theorem split_row (f g : ι → X → ℂ) (p : PairTimes ι) (x : X) :
    row U univ (split f g) p x = tensor U f p.1 x * conj (tensor U g p.2 x) := by
  simp only [row,Fintype.prod_sum_type,split,Sum.elim_inl,Sum.elim_inr,graph,useMap,slot,
    tensor,map_prod]

omit [IsProbabilityMeasure μ] in
theorem split_product (f g : ι → X → ℂ) :
    product μ univ (split f g) = tensorMean μ f * conj (tensorMean μ g) := by
  simp only [product,tensorMean,Fintype.prod_sum_type,split,Sum.elim_inl,Sum.elim_inr,
    integral_conj,map_prod]

private theorem sample_dist {f g : Tests ι X} (hf : ∀ j, BM (f j)) (hg : ∀ j, BM (g j))
    (q : PairTimes ι → ℝ) (hq : prob q) (c : ℂ) :
    expect q (fun p => values μ U univ f p - c * values μ U univ g p) =
    expect q (values μ U univ f) - c * expect q (values μ U univ g) := by
  choose B _ hb using fun j => (hf j).2
  choose C _ hc using fun j => (hg j).2
  rw [← expect_mul]
  exact expect_sub hq (val_bound μ univ hb) (norm_small (val_bound μ univ hc) c le_rfl)

theorem doubled_from_graph (hl : ∀ n, Law (ρ n)) (hu : ∀ i, Pres μ (U i))
    {f : ι → X → ℂ} (hf : ∀ j, BM (f j)) (ind : Independent μ U ρ atTop univ) :
    Doubled μ U ρ f := by
  let c := tensorMean μ f
  let e : ι → X → ℂ := fun _ _ => 1
  have he (i : ι) : BM (e i) := ⟨measurable_const,1,zero_le_one,fun _ => (norm_one).le⟩
  let A := split f f
  let L := split f e
  let R := split e f
  let E := split e e
  have ha : ∀ j, BM (A j) := split_bm hf hf
  have hleft : ∀ j, BM (L j) := split_bm hf he
  have hright : ∀ j, BM (R j) := split_bm he hf
  have hall : ∀ j, BM (E j) := split_bm he he
  have eq (p : PairTimes ι) :
      covariance μ (tensor U f) c p =
        (values μ U univ A p - conj c * values μ U univ L p) -
        c * (values μ U univ R p - conj c * values μ U univ E p) := by
    have hint (v : Tests ι X) (hv : ∀ j, BM (v j)) : Integrable (row U univ v p) μ :=
      (row_bm hu _ hv p).int
    have ha' := (hint A ha).sub' ((hint L hleft).const_mul (conj c))
    have hb' := (hint R hright).sub' ((hint E hall).const_mul (conj c))
    unfold values covariance
    rw [← integral_const_mul,← integral_sub (hint A ha) ((hint L hleft).const_mul (conj c)),
      ← integral_const_mul,← integral_sub (hint R hright) ((hint E hall).const_mul (conj c)),
      ← integral_const_mul,← integral_sub ha' (hb'.const_mul c)]
    refine integral_congr_ae (ae_of_all μ fun x => ?_)
    have one (n : Times ι) : tensor U e n x = 1 := by simp [tensor,e]
    simp only [A,L,R,E,split_row,one,map_one,map_sub]
    ring
  have bnd (v w : Tests ι X) (hv : ∀ j, BM (v j)) (hw : ∀ j, BM (w j)) :
      ∃ B, ∀ p, ‖values μ U univ v p - conj c * values μ U univ w p‖ ≤ B := by
    choose B _ hb using fun j => (hv j).2
    choose C _ hc using fun j => (hw j).2
    exact ⟨_,fun p => (norm_sub_le _ _).trans
      (add_le_add (val_bound μ univ hb p) (norm_small (val_bound μ univ hc) (conj c) le_rfl p))⟩
  obtain ⟨_,b₁⟩ := bnd A L ha hleft
  obtain ⟨_,b₂⟩ := bnd R E hright hall
  have tm : tensorMean μ e = 1 := by simp [tensorMean,e]
  have ht := ((ind A ha).sub ((ind L hleft).const_mul (conj c))).sub
    (((ind R hright).sub ((ind E hall).const_mul (conj c))).const_mul c)
  have zero : (product μ univ A - conj c * product μ univ L) -
      c * (product μ univ R - conj c * product μ univ E) = 0 := by
    simp only [A,L,R,E,split_product,c,tm,map_one]
    ring
  rw [zero] at ht
  refine ht.congr fun n => ?_
  have hq := double_prob (q := ρ n) (hl n)
  change _ = expect _ (covariance μ (tensor U f) c)
  rw [funext eq,expect_sub hq b₁ (norm_small b₂ c le_rfl),expect_mul,
    sample_dist ha hleft _ hq,sample_dist hright hall _ hq]
  rfl

end Dynamics.JointRotation.Join
