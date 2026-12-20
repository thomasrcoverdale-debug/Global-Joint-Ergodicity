import Dynamics.SixthLatticePullback
import Dynamics.FifthSaturationEnd

/-! # A direct entrance for Theorem D on one layout law

The ground object already uses a pair of independent layouts. We
restrict the minimal failure to the first copy. The second copy is
ignored throughout the selected family. -/
open MeasureTheory Filter Topology Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Single

variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}

def first (ι : Type) [Fintype ι] : Finset (Slots ι) :=
  univ.map ⟨Sum.inl,Sum.inl_injective⟩

omit [Fintype ι] in
theorem expect_fst {q : Times ι → ℝ} (h : Law q) {f : Times ι → ℂ}
    {C : ℝ} (b : ∀ t, ‖f t‖ ≤ C) :
    expect (twice q) (fun p => f p.1) = expect q f := by
  simpa [expect_const (show prob q from h)] using
    (product_expect (show prob q from h) b (g := fun _ => 1) (D := 1) (fun _ => by simp))

omit [Fintype ι] in
theorem mass_fst {q : Times ι → ℝ} (h : Law q) (E : Set (Times ι)) :
    Joint.Strip.mass (twice q) (Prod.fst ⁻¹' E) = Joint.Strip.mass q E := by
  let f := E.indicator (fun _ => (1:ℝ))
  have b (t) : f t ∈ Set.Icc (0:ℝ) 1 := by by_cases he : t ∈ E <;> simp [f,he]
  have e : (Prod.fst ⁻¹' E : Set (PairTimes ι)).indicator (fun _ => (1:ℝ)) =
      fun p => f p.1 := by
    ext p
    by_cases hp : p.1 ∈ E <;> simp [f,hp]
  have a := (Joint.Strip.weighted (double_prob (q := q) h) (u := fun p => f p.1)
    (fun p => b p.1)).1
  unfold Joint.Strip.mass Joint.Strip.mean
  rw [e,a.tsum_prod]
  apply tsum_congr
  intro t
  simp only [twice,tsum_mul_right,tsum_mul_left,h.2.tsum_eq,mul_one]
  rfl

omit [Fintype ι] in
theorem relation_fst {J : Type} [Fintype J] (time : Times ι → J → ℤ)
    (hl : ∀ n, Law (ρ n))
    (r : Joint.Strip.FixedRelation (fun p => time p.1) (fun n => twice (ρ n))) :
    Joint.Strip.FixedRelation time ρ := by
  obtain ⟨N,g,a,b,c,d,e⟩ := r
  refine ⟨N,g,a,b,c,d,?_⟩
  have eq : (fun n => Joint.Strip.mass (twice (ρ n))
      (Joint.Strip.roundedEvent (fun p : PairTimes ι => time p.1) N g)) =
      fun n => Joint.Strip.mass (ρ n) (Joint.Strip.roundedEvent time N g) :=
    funext fun n => mass_fst (hl n) (Joint.Strip.roundedEvent time N g)
  rwa [eq] at e

def scalar (μ : Measure X) (U : ι → Equiv.Perm X) (f : ι → X → ℂ) (t : Times ι) :=
  ∫ x, ∏ j, f j ((U j ^ t j) x) ∂μ

def Test (μ : Measure X) (U : ι → Equiv.Perm X) (ρ : ℕ → Times ι → ℝ) (f : ι → X → ℂ) :=
  Tendsto (fun n => expect (ρ n) (scalar μ U f)) atTop (𝓝 (∏ i, ∫ x, f i x ∂μ))

def Pairs (μ : Measure X) (U : ι → Equiv.Perm X) (ρ : ℕ → Times ι → ℝ) :=
  ∀ i j : ι, i ≠ j → ∀ f g : X → ℂ, BM f → BM g →
    Tendsto (fun n => expect (ρ n) (fun t =>
      ∫ x, f ((U i ^ t i) x) * g ((U j ^ t j) x) ∂μ))
      atTop (𝓝 ((∫ x, f x ∂μ) * (∫ x, g x ∂μ)))

theorem test_iff (hl : ∀ n, Law (ρ n)) (f : Tests ι X) (hf : ∀ i, BM (f i)) :
    Test μ U ρ (fun i => f (.inl i)) ↔
      Tendsto (sample μ U ρ (first ι) f) atTop (𝓝 (product μ (first ι) f)) := by
  have eq : values μ U (first ι) f =
      fun p => scalar μ U (fun i => f (.inl i)) p.1 := by
    funext p
    simp [values,row,first,prod_map,graph,useMap,slot,scalar]
  choose B _ hb using fun i => (hf i).2
  have bound (t) : ‖scalar μ U (fun i => f (.inl i)) t‖ ≤ ∏ j ∈ first ι, B j := by
    rw [← show values μ U (first ι) f (t,t) = _ from congrFun eq (t,t)]
    exact val_bound μ _ hb _
  have same (n) : sample μ U ρ (first ι) f n =
      expect (ρ n) (scalar μ U fun i => f (.inl i)) := by
    rw [sample,eq,expect_fst (hl n) bound]
  rw [funext same]
  simp [Test,product,first,prod_map]

omit [Fintype ι] in
theorem pair (hl : ∀ n, Law (ρ n)) (hp : Pairs μ U ρ)
    {i j : ι} (ne : i ≠ j) :
    Independent μ U ρ atTop {Sum.inl i,Sum.inl j} := by
  intro f hf
  let s : Finset (Slots ι) := {Sum.inl i,Sum.inl j}
  let H := fun t : Times ι =>
    ∫ x, f (.inl i) ((U i ^ t i) x) * f (.inl j) ((U j ^ t j) x) ∂μ
  have eq : values μ U s f = fun p => H p.1 := by
    funext p
    simp [values,row,s,ne,graph,useMap,slot,H]
  choose B _ hb using fun i => (hf i).2
  have bound (t) : ‖H t‖ ≤ ∏ j ∈ s, B j := by
    rw [← show values μ U s f (t,t) = H t from congrFun eq (t,t)]
    exact val_bound μ _ hb _
  have same (n) : sample μ U ρ s f n = expect (ρ n) H := by
    rw [sample,eq,expect_fst (hl n) bound]
  change Tendsto (sample μ U ρ s f) _ _
  rw [funext same]
  simpa [product,ne,H] using hp i j ne _ _ (hf (.inl i)) (hf (.inl j))

end Dynamics.JointRotation.Join.Single
