import Dynamics.AdvanceMarkedProfiles
import Dynamics.JoinLaw

/-!
From the averaged graph joining to a distribution of individual graph
joinings. Each support point retains the marginal law and simultaneous
shift invariance. Proper marginals are only asserted for the average.
-/
open Filter MeasureTheory Topology
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join

variable {A K X ι : Type} [TopologicalSpace K]
  {q : ℕ → A → ℝ} {u : Ultrafilter ℕ} {g : A → K} {k : K}

theorem Occurs.mem_closure (hk : Occurs q u g k) : k ∈ closure (Set.range g) := by
  apply mem_closure_iff.mpr
  intro V ho hv
  obtain ⟨c,hc,h⟩ := hk V (ho.mem_nhds hv)
  obtain ⟨n,hn⟩ := h.exists
  by_contra he
  have empty : g ⁻¹' V = ∅ := Set.eq_empty_of_forall_not_mem fun a ha =>
    he ⟨g a,ha,Set.mem_range_self _⟩
  rw [empty] at hn
  simp [Joint.Strip.mass,Joint.Strip.mean] at hn
  exact not_le.mpr hc hn

variable [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}
  [MeasurableSpace K] {code : X → K}

/-- The law for one layout. There is no averaging here. -/
def pointLaw (hu : ∀ i, Pres μ (U i)) (hc : Measurable code) (p : PairTimes ι) :
    ProbabilityMeasure (Slots ι → K) :=
  ⟨μ.map (observed U code p),isProbabilityMeasure_map (observed_meas hu hc p).aemeasurable⟩

variable [TopologicalSpace.MetrizableSpace K] [BorelSpace K] [SecondCountableTopology K]
  [Fintype ι] [CompactSpace K]

omit [TopologicalSpace.MetrizableSpace K] [CompactSpace K] in
theorem point_integral (hu : ∀ i, Pres μ (U i)) (hc : Measurable code) (p : PairTimes ι)
    {F : (Slots ι → K) → ℂ} (hF : Continuous F) :
    (∫ y, F y ∂(pointLaw hu hc p : Measure (Slots ι → K))) =
      ∫ x, F (observed U code p x) ∂μ :=
  integral_map (observed_meas hu hc p).aemeasurable hF.aestronglyMeasurable

theorem GraphLimit.distribution {ν : Measure (Slots ι → K)}
    (hg : GraphLimit μ U ρ u code ν) (hl : ∀ n, Law (ρ n))
    (hu : ∀ i, Pres μ (U i)) (hc : Measurable code) :
    NestedLimit (fun n => twice (ρ n)) u (pointLaw hu hc) ν := by
  refine nested_limit (fun n => double_prob (q := ρ n) (hl n)) u _ ?_
  intro F hF
  simp_rw [point_integral hu hc _ hF]
  exact hg F hF

variable {θ : ProbabilityMeasure (Slots ι → K)}
  {hu : ∀ i, Pres μ (U i)} {hc : Measurable code}
  {r : ℕ → PairTimes ι → ℝ}

theorem Occurs.marginal (hk : Occurs r u (pointLaw hu hc) θ) (j : Slots ι) :
    (θ : Measure (Slots ι → K)).map (fun y => y j) = μ.map code := by
  apply measure_ext
  intro F hF
  rw [integral_map (measurable_pi_apply j).aemeasurable hF.aestronglyMeasurable,
    integral_map hc.aemeasurable hF.aestronglyMeasurable]
  let H (y : Slots ι → K) := F (y j)
  have hH : Continuous H := hF.comp (continuous_apply j)
  have he := isClosed_eq (continuous_law_test hH)
    (continuous_const (y := ∫ x, F (code x) ∂μ))
  refine (closure_minimal ?_ he) hk.mem_closure
  rintro _ ⟨p,rfl⟩
  change (∫ y, H y ∂(pointLaw hu hc p : Measure (Slots ι → K))) = _
  rw [point_integral hu hc p hH]
  exact pres_integral_complex μ (preserve hu j) (slot p j) (fun x => F (code x))

theorem Occurs.invariant (hk : Occurs r u (pointLaw hu hc) θ)
    (co : ∀ i j, Commute (U i) (U j))
    (i : ι) (m : ℤ) (T : K → K) (ht : Continuous T)
    (eq : ∀ x, code ((U i ^ m) x) = T (code x)) :
    MeasurePreserving (fun y : Slots ι → K => fun j => T (y j))
      (θ : Measure (Slots ι → K)) (θ : Measure (Slots ι → K)) := by
  let D (y : Slots ι → K) := fun j => T (y j)
  have hD : Continuous D := continuous_pi fun j => ht.comp (continuous_apply j)
  refine ⟨hD.measurable,?_⟩
  apply measure_ext
  intro F hF
  rw [integral_map hD.measurable.aemeasurable hF.aestronglyMeasurable]
  have he := isClosed_eq (continuous_law_test (hF.comp hD)) (continuous_law_test hF)
  refine (closure_minimal ?_ he) hk.mem_closure
  rintro _ ⟨p,rfl⟩
  change (∫ y, (F ∘ D) y ∂(pointLaw hu hc p : Measure (Slots ι → K))) =
    ∫ y, F y ∂(pointLaw hu hc p : Measure (Slots ι → K))
  rw [point_integral hu hc p (hF.comp hD),point_integral hu hc p hF]
  symm
  rw [← pres_integral_complex μ (hu i) m]
  refine integral_congr_ae (ae_of_all μ fun x => ?_)
  apply congrArg F
  funext j
  have commute : Commute (U i) (useMap U j) := by cases j <;> exact co i _
  change code ((useMap U j ^ slot p j) ((U i ^ m) x)) = T (code ((useMap U j ^ slot p j) x))
  rw [← eq,← Equiv.Perm.mul_apply,(commute.symm.zpow_zpow _ _).eq,Equiv.Perm.mul_apply]

omit [TopologicalSpace.MetrizableSpace K] [SecondCountableTopology K] [CompactSpace K] in
/-- Select an individual graph law on which a given nonzero averaged
test is nonzero, while preserving every neighborhood lower bound. -/
theorem NestedLimit.select {b : Measure K} {f : A → ProbabilityMeasure K}
    (h : NestedLimit q u f b) {F : K → ℂ} (hF : Continuous F)
    (hne : (∫ y, F y ∂b) ≠ 0) :
    ∃ t : ProbabilityMeasure K, Occurs q u f t ∧ (∫ y, F y ∂(t : Measure K)) ≠ 0 := by
  letI : MeasurableSpace (ProbabilityMeasure K) := borel _
  obtain ⟨σ,_,_,hb,hs⟩ := h
  rw [← hb F hF] at hne
  obtain ⟨k,_,hk,hn,_⟩ := choose_profile (r := id) hs hne
    (ae_of_all _ fun _ => True.intro) (fun _ : Unit => Set.univ)
  exact ⟨k,hk,hn⟩

end Dynamics.JointRotation.Join
