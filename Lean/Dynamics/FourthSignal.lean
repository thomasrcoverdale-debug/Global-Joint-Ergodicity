import Dynamics.FourthDictionary

/-! One nonconstant exact line on a positive set of conditional laws
suffices for a fixed tuple with a return on the sampled layouts.
There is no measurability hypothesis on the original line witnesses. -/
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Classical InnerProductSpace
noncomputable section
namespace Dynamics.JointRotation.Join

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1100000
variable {I K : Type} [Fintype I] [MeasurableSpace K]
  {m : Measure K} {k : ProbabilityMeasure (I → K)}
  {d : K → ℕ → Bool} {f : I → K → ℂ}
  {κ : Kernel (ℕ → Bool) K} {ξ : Kernel (I → ℕ → Bool) (I → K)}
  {χ : I → Option (I → ℕ) → K → ℂ}

theorem ExactList.signal (L : ExactList k m d κ ξ χ) [IsMarkovKernel ξ]
    (R : RotationData k m d f κ ξ) (i : I)
    (visible : ∃ᶠ q in ae (k.toMeasure.map (rotationTuple d)),
      ∃ a, ExactProduct (ξ q) a ∧ ¬ ∃ c : ℂ, ∀ᵐ x ∂κ (q i), a i x = c) :
    ∃ n : I → ℕ, ∃ᶠ q in ae (k.toMeasure.map (rotationTuple d)),
      (∫ y, ∏ j, χ j (some n) (y j) ∂ξ q) ≠ 0 := by
  by_contra! bad
  have allzero (n : I → ℕ) : ∀ᵐ q ∂k.toMeasure.map (rotationTuple d),
      (∫ y, ∏ j, χ j (some n) (y j) ∂ξ q) = 0 := by
    simpa only [not_frequently,not_ne_iff] using bad n
  apply visible
  filter_upwards [L.tuples,R.regular,ae_all_iff.mpr allzero] with q hq reg hzero
  rintro ⟨a,ha,hne⟩
  obtain ⟨n,hn⟩ := hq.2 a ha
  cases n with
  | none =>
    obtain ⟨c,_,ec⟩ := hn i
    exact hne ⟨c,by simpa only [L.identity,mul_one] using ec⟩
  | some n =>
    choose c _ ec using hn
    have eq (j : I) : ∀ᵐ y ∂ξ q, a j (y j) = c j * χ j (some n) (y j) :=
      (reg.2.1 j).quasiMeasurePreserving.ae (ec j)
    obtain ⟨b,hb,eb⟩ := ha.2.2
    have z : b = 0 := by
      calc
        b = ∫ _y, b ∂ξ q := by simp
        _ = ∫ y, (∏ j, c j) * ∏ j, χ j (some n) (y j) ∂ξ q := by
          apply integral_congr_ae
          filter_upwards [eb,ae_all_iff.mpr eq] with y hy hi
          rw [← hy,← prod_mul_distrib]
          exact prod_congr rfl fun j _ => hi j
        _ = 0 := by rw [integral_const_mul,hzero n,mul_zero]
    simp [z] at hb

theorem ExactList.activity [IsMarkovKernel κ] [IsMarkovKernel ξ]
    (L : ExactList k m d κ ξ χ) (R : RotationData k m d f κ ξ)
    {n : I → ℕ}
    (h : ∃ᶠ q in ae (k.toMeasure.map (rotationTuple d)),
      (∫ y, ∏ j, χ j (some n) (y j) ∂ξ q) ≠ 0) (i : I) :
    ∃ᶠ t in ae (m.map d), ¬ ∃ c : ℂ, ∀ᵐ x ∂κ t, χ i (some n) x = c := by
  intro e
  apply h
  filter_upwards [R.regular,(R.marginal i).quasiMeasurePreserving.ae (L.centered i n),
    (R.marginal i).quasiMeasurePreserving.ae e] with q hq hz he
  obtain ⟨c,hc⟩ := not_not.mp he
  have ec : c = 0 := by
    have t : (∫ x, χ i (some n) x ∂κ (q i)) = c :=
      (integral_congr_ae hc).trans (by simp)
    exact t.symm.trans hz
  subst c
  apply not_ne_iff.mpr
  apply integral_eq_zero_of_ae
  filter_upwards [(hq.2.1 i).quasiMeasurePreserving.ae hc] with y hy
  exact prod_eq_zero (mem_univ i) hy

variable {ι : Type} {ρ : ℕ → Times ι → ℝ} {u : Ultrafilter ℕ}
  {g : PairTimes ι → ProbabilityMeasure (I → K)}
  [TopologicalSpace K] [TopologicalSpace.MetrizableSpace K] [BorelSpace K]
  [CompactSpace K] [SecondCountableTopology K] [IsProbabilityMeasure m]

/-- The chosen index and marked rotation event are independent of N.
The same index specifies all partners. -/
theorem ExactList.actual [IsMarkovKernel κ] [IsMarkovKernel ξ]
    (L : ExactList k m d κ ξ χ) (R : RotationData k m d f κ ξ) (i : I)
    (visible : ∃ᶠ q in ae (k.toMeasure.map (rotationTuple d)),
      ∃ a, ExactProduct (ξ q) a ∧ ¬ ∃ c : ℂ, ∀ᵐ x ∂κ (q i), a i x = c)
    (hl : ∀ n, Law (ρ n)) (hu : (u : Filter ℕ) ≤ atTop)
    (occ : Occurs (fun n => twice (ρ n)) u g k) (hs : Sides m k) (hg : ∀ a, Sides m (g a)) :
    ∃ (n : I → ℕ) (A : Set (ℕ → Bool)), MeasurableSet A ∧
      (∀ j, ∃ᶠ t in ae (m.map d), ¬ ∃ c : ℂ, ∀ᵐ x ∂κ t, χ j (some n) x = c) ∧
      tensorValue (rotationCut d (fun j => χ j (some n)) i A) k ≠ 0 ∧
      Joint.Strip.Positive (fun N => Joint.Strip.mean (twice (ρ N))
        (fun a => ‖tensorValue (rotationCut d (fun j => χ j (some n)) i A) (g a)‖)) := by
  obtain ⟨n,hn⟩ := L.signal R i visible
  obtain ⟨A,hA,hk,pos⟩ := R.detect_return i (fun j => L.bounded j (some n)) hn hl hu occ hs hg
  exact ⟨n,A,hA,L.activity R hn,hk,pos⟩

end Dynamics.JointRotation.Join
