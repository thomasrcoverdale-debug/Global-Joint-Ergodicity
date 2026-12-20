import Dynamics.JHaar
import Mathlib.Topology.UrysohnsLemma
open Filter MeasureTheory Topology
open scoped BigOperators ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation
variable {ι X A : Type} [Fintype ι]

open scoped Classical
/-- A set admitting arbitrarily small finite-dimensional or compact rotation tests.
Different approximations may use different groups. The closed buffer permits rounding. -/
def SmallEvent (S : Set (PairTimes ι)) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (K : Type) (_ : CommGroup K) (_ : TopologicalSpace K) (_ : IsTopologicalGroup K)
      (_ : CompactSpace K) (_ : T2Space K) (_ : MeasurableSpace K) (_ : BorelSpace K)
      (μ : Measure K) (_ : IsProbabilityMeasure μ) (_ : μ.IsMulLeftInvariant)
      (a b : ι → K) (F V : Set K),
      separates K ∧ DenseRange (walk a b) ∧ IsClosed F ∧ IsOpen V ∧
        F ⊆ V ∧ μ.real V < ε ∧ ∀ p ∈ S, walk a b p ∈ F

def mass (q : A → ℝ) (S : Set A) := ∑' m, q m * S.indicator (fun _ => (1:ℝ)) m

theorem event_majorant {q : A → ℝ} (hq : prob q) (S : Set A)
    (u : A → ℝ) (hu : ∀ p, u p ∈ Set.Icc (0 : ℝ) 1) (he : ∀ p ∈ S, u p = 1) :
    mass q S ≤ (expect q fun p => (u p : ℂ)).re := by
  have hs (v : A → ℝ) (hv : ∀ p, v p ∈ Set.Icc (0 : ℝ) 1) :
      Summable (fun p => q p * v p) := by
    refine Summable.of_nonneg_of_le (fun i => mul_nonneg (hq.1 i) (hv i).1)
      (fun i => mul_le_of_le_one_right (hq.1 i) (hv i).2) hq.2.summable
  have hq' := hs (S.indicator (fun _ => (1:ℝ))) (fun i => by
    by_cases hi : i ∈ S <;> simp [hi])
  have hm : expect q (fun p => (u p : ℂ)) = ((∑' p, q p * u p : ℝ) : ℂ) := by
    simp [expect,Complex.ofReal_tsum]
  rw [hm,Complex.ofReal_re]
  apply hq'.tsum_le_tsum _ (hs u hu)
  intro i
  apply mul_le_mul_of_nonneg_left _ (hq.1 i)
  by_cases hi : i ∈ S
  · simp [hi,he i hi]
  · simpa [hi] using (hu i).1

theorem small_event_limit {ρ : ℕ → Times ι → ℝ} (h : ∀ n, Law (ρ n))
    (hc : Cancels ρ) {S : Set (PairTimes ι)} (hs : SmallEvent S) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, mass (twice (ρ n)) S < δ := by
  obtain ⟨K,kg,kt,ki,kc,k2,km,kb,μ,mp,ml,a,b,F,V,sep,hd,hF,hV,sub,ltv,he⟩ := hs δ hδ
  obtain ⟨f,h0,h1,hb⟩ := exists_continuous_zero_one_of_isClosed hV.isClosed_compl hF
    (Set.disjoint_left.mpr fun _ hnv hf => hnv (sub hf))
  have fi : Integrable f μ :=
    (integrable_const (1:ℝ)).mono' f.continuous.aestronglyMeasurable
      (ae_of_all _ fun x => by simpa [Real.norm_eq_abs,abs_of_nonneg (hb x).1] using (hb x).2)
  have le : (∫ x, f x ∂μ) ≤ μ.real V := by
    have hVI := (integrable_const (μ := μ) (1 : ℝ)).indicator hV.measurableSet
    have hi : (∫ x, f x ∂μ) ≤ ∫ x, V.indicator (fun _ => (1:ℝ)) x ∂μ := by
      apply integral_mono fi hVI
      intro x
      by_cases hmem : x ∈ V
      · simpa [hmem] using (hb x).2
      · simp [hmem,show f x = 0 from h0 (Set.mem_compl hmem)]
    simpa [integral_indicator hV.measurableSet] using hi
  let g : C(K,ℂ) := ⟨fun x => (f x : ℂ),Complex.continuous_ofReal.comp f.continuous⟩
  have hv := (Complex.continuous_re.tendsto _).comp (double_haar (μ := μ) h hc hd sep g)
  have hl : (∫ x, g x ∂μ).re < δ := by
    have heq : (∫ x, g x ∂μ) = ((∫ x, f x ∂μ : ℝ) : ℂ) :=
      integral_ofReal (𝕜 := ℂ) (f := ⇑f) (μ := μ)
    rw [heq,Complex.ofReal_re]
    exact le.trans_lt ltv
  filter_upwards [hv.eventually (gt_mem_nhds hl)] with n hn
  exact lt_of_le_of_lt (event_majorant (double_prob (q := ρ n) (h n)) S
    (fun m => f (walk a b m)) (fun m => hb _) (fun m hm => h1 (he m hm))) hn
end Dynamics.JointRotation

