import Dynamics.AdvanceBridge

/-! Restrict an individual law and every sampled layout to the active
coordinates. The weights and the index of each sampled layout are unchanged. -/
open MeasureTheory Filter Topology Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join
set_option synthInstance.maxSize 1024
variable {ι K L A : Type} [TopologicalSpace K] [TopologicalSpace L]
  {q : ℕ → A → ℝ} {u : Ultrafilter ℕ} {g : A → K} {k : K}

theorem Occurs.push (h : Occurs q u g k) (F : K → L) (hf : Continuous F) :
    Occurs q u (fun a => F (g a)) (F k) :=
  fun _ hv => h _ (hf.continuousAt hv)

variable [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
  {s : Finset ι} {m : Measure K} {ν : ProbabilityMeasure (ι → K)}

def keep (s : Finset ι) (ν : ProbabilityMeasure (ι → K)) : ProbabilityMeasure (s → K) :=
  ν.map (measurable_pi_lambda _ (fun j : s => measurable_pi_apply (j.val : ι))).aemeasurable

omit [TopologicalSpace K] [BorelSpace K] [SecondCountableTopology K] in
theorem Sides.keep (h : Sides m ν) (s : Finset ι) : Sides m (keep s ν) := by
  intro i
  change Measure.map (fun y : s → K => y i) (Measure.map (fun y : ι → K => fun j : s => y j.val)
    (ν : Measure (ι → K))) = _
  have hm : Measurable (fun y : ι → K => fun j : s => y j.val) :=
    measurable_pi_lambda _ fun _ => measurable_pi_apply _
  rw [Measure.map_map (measurable_pi_apply i) hm]
  exact h i.val

variable [Fintype ι] [TopologicalSpace.MetrizableSpace K] [CompactSpace K]

omit [TopologicalSpace.MetrizableSpace K] [CompactSpace K] in
theorem Occurs.keep {G : A → ProbabilityMeasure (ι → K)} (h : Occurs q u G ν) (s : Finset ι) :
    Occurs q u (fun a => Join.keep s (G a)) (Join.keep s ν) := by
  have hc : Continuous (fun y : ι → K => fun i : s => y i.val) :=
    continuous_pi fun i => continuous_apply i.val
  exact h.push (Join.keep s) (ProbabilityMeasure.continuous_map hc)

omit [Fintype ι] [CompactSpace K] [TopologicalSpace.MetrizableSpace K] in
theorem keep_value (s : Finset ι) (ν : ProbabilityMeasure (ι → K)) (f : ι → K → ℂ)
    (hf : ∀ i, Continuous (f i)) :
    tensorValue (fun j : s => f j.val) (keep s ν) = ∫ y, ∏ i ∈ s, f i (y i) ∂ν.toMeasure := by
  have hm : Measurable (fun y : ι → K => fun j : s => y j.val) :=
    measurable_pi_lambda _ fun _ => measurable_pi_apply _
  have hc : Continuous (fun y : s → K => ∏ j : s, f j.val (y j)) :=
    continuous_finset_prod _ (fun j _ => (hf _).comp (continuous_apply j))
  rw [tensorValue,keep,ProbabilityMeasure.toMeasure_map,integral_map hm.aemeasurable
      hc.aestronglyMeasurable]
  simp only [← prod_coe_sort s]

end Dynamics.JointRotation.Join
end

/-! A local approximation test at one true support point. There is no
profile condition at other points and no need for a measurable rule
selecting the extension. Covers are needed only for terms with positive
mean norm in the given sampling sequence. -/
open MeasureTheory Filter Topology Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join
set_option synthInstance.maxSize 1024
variable {ι I K : Type} [Fintype ι] [Fintype I] [MeasurableSpace K]
  {ρ : ℕ → Times ι → ℝ} {u : Ultrafilter ℕ}
  {g : PairTimes ι → ProbabilityMeasure (I → K)} {k : ProbabilityMeasure (I → K)}

def LocalTerms (ρ : ℕ → Times ι → ℝ) (g : PairTimes ι → ProbabilityMeasure (I → K))
    (k : ProbabilityMeasure (I → K)) : Prop :=
  ∃ (B J : Type) (_ : MeasurableSpace B) (τ : Measure B) (P : J → Set B) (b : B)
    (f : I → K → ℂ) (Y : Type) (_ : MeasurableSpace Y) (η : Measure Y) (_ : IsProbabilityMeasure η)
    (x : Y → K) (T : PairTimes ι → I → Y → Y) (ψ : I → J → Y → ℂ),
    RobustProfiles τ P b ∧ (∀ i, BM (f i)) ∧ tensorValue f k ≠ 0 ∧ Measurable x ∧
    (∀ a i, MeasurePreserving (T a i) η η) ∧
    (∀ a, MeasurePreserving (fun y i => x (T a i y)) η (g a).toMeasure) ∧
    (∀ i j, BM (ψ i j)) ∧
    (∀ i, SlotApprox η (fun F => ∃ s : Finset J,
      (∀ j ∈ s, b ∈ P j) ∧ F = fun y => ∑ j ∈ s, ψ i j y) (f i ∘ x)) ∧
    ∀ (E : Finset J) (w : I → J), (∀ j ∈ E, b ∈ P j) →
      0 < τ {y | ∀ j ∈ E, y ∈ P j} → (∀ i, w i ∈ E) →
      let H := fun a => ∫ y, ∏ i, ψ i (w i) (T a i y) ∂η
      Joint.Strip.Positive (fun n => Joint.Strip.mean (twice (ρ n)) (fun a => ‖H a‖)) →
      ∀ ε > 0, ScoreCover H ε

variable [TopologicalSpace K] [BorelSpace K] [SecondCountableTopology K]
  [TopologicalSpace.MetrizableSpace K] [CompactSpace K] {m : Measure K} [IsProbabilityMeasure m]

theorem LocalTerms.witness (h : LocalTerms ρ g k) (hl : ∀ n, Law (ρ n))
    (hu : (u : Filter ℕ) ≤ atTop) (occ : Occurs (fun n => twice (ρ n)) u g k)
    (hs : Sides m k) (hg : ∀ a, Sides m (g a)) : LocalWitness ρ := by
  obtain ⟨B,J,_,τ,P,b,f,Y,_,η,_,x,T,ψ,hb,hf,hn,hx,hT,lift,hψ,hd,cover⟩ := h
  obtain ⟨E,w,hE,hpos,hw,signal⟩ := occ.common_terms (fun n => double_prob (q := ρ n) (hl n))
    hu hs hg hf hn hx hT lift hb ψ hψ hd
  exact (rotation_of_score_cover hl signal (cover E w hE hpos hw signal)).toLocalWitness hl

end Dynamics.JointRotation.Join
