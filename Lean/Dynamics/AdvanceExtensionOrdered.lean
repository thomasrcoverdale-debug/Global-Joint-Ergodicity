import Dynamics.JoinPlanes
import Dynamics.AdvanceMarkedCompact

/-! Ordered limits on all finite arrays. Layouts may have infinite support.
The last axis is taken first. No dependency between the convergence rates
for the different axes is required. -/
open MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Ordered

variable {P K : Type} (q : ℕ → P → ℝ) (u : Ultrafilter ℕ)

/-- An iterated scalar average, with the last index sent to its limit first. -/
def avg : (d : ℕ) → ((Fin d → P) → ℂ) → ℂ
  | 0, F => F Fin.elim0
  | d+1, F => avg d (fun a => limUnder (u : Filter ℕ)
      (fun n => expect (q n) (fun p => F (Fin.snoc a p))))

variable [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
  [CompactSpace K] [SecondCountableTopology K] [T2Space K]

/-- Probability law representing every continuous test of a measure chosen
by a finite ordered sequence of layouts. -/
theorem law (hq : ∀ n, prob (q n)) (d : ℕ)
    (g : (Fin d → P) → Measure K) (hg : ∀ a, IsProbabilityMeasure (g a)) :
    ∃ σ : Measure K, IsProbabilityMeasure σ ∧
      ∀ F : K → ℂ, Continuous F →
      (∫ y, F y ∂σ) = avg q u d (fun a => ∫ y, F y ∂g a) := by
  induction d with
  | zero => exact ⟨_,hg Fin.elim0,fun _ _ => rfl⟩
  | succ d ih =>
    let ν (a : Fin d → P) (n : ℕ) :=
      Measure.sum (fun p => ENNReal.ofReal (q n p) • g (Fin.snoc a p))
    haveI pn (a n) : IsProbabilityMeasure (ν a n) := by
      constructor
      rw [show ν a n = Measure.sum _ from rfl,Measure.sum_apply _ MeasurableSet.univ]
      simp only [Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
      rw [← ENNReal.ofReal_tsum_of_nonneg (hq n).1 (hq n).2.summable,
        (hq n).2.tsum_eq,ENNReal.ofReal_one]
    choose η pη hη using fun a => probability_limit (ν a) u
    obtain ⟨σ,pσ,hσ⟩ := ih η pη
    refine ⟨σ,pσ,fun F hF => ?_⟩
    rw [hσ F hF,avg]
    apply congrArg (avg q u d)
    funext a
    refine (Tendsto.limUnder_eq ?_).symm
    refine (hη a F hF).congr fun n => ?_
    have hi : Integrable F (ν a n) :=
      hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    unfold ν at hi ⊢
    rw [integral_sum_measure hi]
    refine tsum_congr fun p => ?_
    rw [integral_smul_measure, ENNReal.toReal_ofReal ((hq n).1 p),Complex.real_smul]

/-- An arbitrary compact-valued statistic of the layouts has a law. -/
theorem push (hq : ∀ n, prob (q n)) (d : ℕ) (g : (Fin d → P) → K) :
    ∃ σ : Measure K, IsProbabilityMeasure σ ∧
      ∀ F : K → ℂ, Continuous F →
        (∫ y, F y ∂σ) = avg q u d (fun a => F (g a)) := by
  obtain ⟨σ,hs,h⟩ := law q u hq d (fun a => Measure.dirac (g a)) (fun _ => inferInstance)
  refine ⟨σ,hs,fun F hf => ?_⟩
  simpa only [integral_dirac] using h F hf


end Dynamics.JointRotation.Join.Ordered

namespace Dynamics.JointRotation.Join.Ordered
open TopologicalSpace

variable {ι X K : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}
  [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K] [CompactSpace K]
  [MetrizableSpace K] [SecondCountableTopology K] {code : X → K}
  {u : Ultrafilter ℕ} {s : Finset (Slots ι)} {d : ℕ}

abbrev Cube (ι K : Type) (d : ℕ) := (Fin d → Slots ι) → K
abbrev Label (ι K : Type) [MeasurableSpace K] (d : ℕ) := ProbabilityMeasure (Cube ι K d)

/-- The fixed-layout array, coded in a compact observation space. -/
def cube (U : ι → Equiv.Perm X) (code : X → K) (a : Fin d → PairTimes ι) (x : X) :
    Cube ι K d := fun w => code (face U a x w)

omit [Fintype ι] [IsProbabilityMeasure μ] [TopologicalSpace K] [BorelSpace K]
    [CompactSpace K] [MetrizableSpace K] [SecondCountableTopology K] in
theorem cube_meas (hu : ∀ i, Pres μ (U i)) (hc : Measurable code) (a : Fin d → PairTimes ι) :
    Measurable (cube U code a) :=
  measurable_pi_lambda _ fun w => hc.comp ((measurable_pi_apply w).comp (face_meas hu a))

def atom (hu : ∀ i, Pres μ (U i)) (hc : Measurable code) (a : Fin d → PairTimes ι) :
    Label ι K d := ⟨μ.map (cube U code a),isProbabilityMeasure_map (cube_meas hu hc a).aemeasurable⟩

def read (j : Slots ι) (y : Cube ι K (d+1)) : Cube ι K d := fun w => y (Fin.snoc w j)

omit [Fintype ι] [MeasurableSpace X] [TopologicalSpace K] [MeasurableSpace K]
    [BorelSpace K] [CompactSpace K] [MetrizableSpace K] [SecondCountableTopology K] in
theorem read_cube (j : Slots ι) (a : Fin d → PairTimes ι) (p : PairTimes ι) (x : X) :
    read j (cube U code (Fin.snoc a p) x) = cube U code a (graph U p x j) := by
  funext w
  simp only [read,cube,face,List.ofFn_succ',Fin.snoc_castSucc,Fin.snoc_last,
    List.concat_eq_append,List.prod_append,List.prod_singleton,Subgroup.coe_mul,
    Equiv.Perm.mul_apply,move_apply]

omit [Fintype ι] [MeasurableSpace K] [BorelSpace K] [CompactSpace K]
    [MetrizableSpace K] [SecondCountableTopology K] in
theorem read_cont (j : Slots ι) : Continuous (read (K := K) (d := d) j) :=
  continuous_pi fun _ => continuous_apply _

def drop (j : Slots ι) (θ : Label ι K (d+1)) : Label ι K d :=
  θ.map (read_cont j).measurable.aemeasurable

omit [CompactSpace K] [MetrizableSpace K] in
theorem drop_cont (j : Slots ι) : Continuous (drop (K := K) (d := d) j) :=
  ProbabilityMeasure.continuous_map (read_cont j)

omit [CompactSpace K] [MetrizableSpace K] in
theorem drop_atom (hu : ∀ i, Pres μ (U i)) (hc : Measurable code)
    (j : Slots ι) (a : Fin d → PairTimes ι) (p : PairTimes ι) :
    drop j (atom hu hc (Fin.snoc a p)) = atom hu hc a := by
  apply ProbabilityMeasure.toMeasure_injective
  change (μ.map (cube U code (Fin.snoc a p))).map (read j) = μ.map (cube U code a)
  rw [Measure.map_map (read_cont j).measurable (cube_meas hu hc _)]
  have he : read j ∘ cube U code (Fin.snoc a p) =
      cube U code a ∘ (useMap U j ^ slot p j) := funext (read_cube j a p)
  rw [he,← Measure.map_map (cube_meas hu hc _) ((preserve hu j) (slot p j)).measurable,
    ((preserve hu j) (slot p j)).map_eq]

local instance (priority := high) labelMeas : MeasurableSpace (Label ι K d) := borel _
local instance (priority := high) labelBorel : BorelSpace (Label ι K d) := ⟨rfl⟩
local instance (priority := high) labelCompact : CompactSpace (Label ι K d) :=
  compact_probabilities _
local instance (priority := high) labelMetric : MetricSpace (Label ι K d) :=
  metrizableSpaceMetric _

/-- The joint distribution of graph laws after all ordered limits. -/
def Dist (hu : ∀ i, Pres μ (U i)) (hc : Measurable code)
    (ρ : ℕ → Times ι → ℝ) (u : Ultrafilter ℕ) (σ : Measure (Label ι K d)) : Prop :=
    IsProbabilityMeasure σ ∧ ∀ F : Label ι K d → ℂ, Continuous F →
      (∫ θ, F θ ∂σ) = avg (fun n => twice (ρ n)) u d (fun a => F (atom hu hc a))

theorem distributions (hu : ∀ i, Pres μ (U i)) (hc : Measurable code)
    (hl : ∀ n, Law (ρ n)) (u : Ultrafilter ℕ) :
    ∃ σ : ∀ d, Measure (Label ι K d), ∀ d, Dist hu hc ρ u (σ d) := by
  apply Classical.axiomOfChoice
  intro d
  exact push (fun n => twice (ρ n)) u (fun n => double_prob (q := ρ n) (hl n)) d (atom hu hc)

variable {hu : ∀ i, Pres μ (U i)} {hc : Measurable code}
    {σ : Measure (Label ι K (d+1))} {τ : Measure (Label ι K d)}

omit [CompactSpace K] in
/-- Discarding the innermost layout sends the higher distribution to the lower one. -/
theorem Dist.project (hσ : Dist hu hc ρ u σ) (hτ : Dist hu hc ρ u τ)
    (hl : ∀ n, Law (ρ n)) (j : Slots ι) : MeasurePreserving (drop j) σ τ := by
  haveI := hσ.1
  haveI := hτ.1
  refine ⟨(drop_cont j).measurable,measure_ext fun F hF => ?_⟩
  erw [integral_map (drop_cont j).measurable.aemeasurable hF.aestronglyMeasurable,
    hσ.2 _ (hF.comp (drop_cont j)),hτ.2 F hF,avg]
  apply congrArg (avg _ u d)
  funext a
  apply Tendsto.limUnder_eq
  refine tendsto_const_nhds.congr fun n => ?_
  simp only [Function.comp_apply,drop_atom,expect_const (double_prob (q := ρ n) (hl n))]

omit [MetrizableSpace K] in
/-- Equation (8) after all the ordered limits, retaining the earlier graph law
as a fully tested random variable. -/
theorem Dist.proper (hσ : Dist hu hc ρ u σ) (hτ : Dist hu hc ρ u τ)
    (hs : Minimal μ U ρ u s) {t : Finset (Slots ι)} (ht : t ⊂ s) (j₀ : Slots ι)
    (φ : Label ι K d → ℂ) (hφ : Continuous φ)
    (F : Slots ι → Cube ι K d → ℂ) (hF : ∀ j, Continuous (F j)) :
    (∫ θ, φ (drop j₀ θ) * (∫ y, ∏ j ∈ t, F j (read j y) ∂(θ : Measure _)) ∂σ) =
    ∫ θ, φ θ * ∏ j ∈ t, (∫ y, F j y ∂(θ : Measure _)) ∂τ := by
  have h0 : Continuous (fun y : Cube ι K (d+1) => ∏ j ∈ t, F j (read j y)) :=
    continuous_finset_prod _ fun j _ => (hF j).comp (read_cont j)
  erw [hσ.2 _ ((hφ.comp (drop_cont j₀)).mul (continuous_law_test h0)),
      hτ.2 _ (hφ.mul (continuous_finset_prod _ fun j _ => continuous_law_test (hF j))),avg]
  apply congrArg (avg _ u d)
  funext a
  let v (j : Slots ι) (x : X) := F j (cube U code a x)
  have hv : ∀ j, BM (v j) := by
    intro j
    obtain ⟨C,hC⟩ := (isCompact_range (hF j).norm).bddAbove
    exact ⟨(hF j).measurable.comp (cube_meas hu hc a),max C 0,le_max_right _ _,
      fun x => (hC (Set.mem_range_self (cube U code a x))).trans (le_max_left _ _)⟩
  have hk (j : Slots ι) : (∫ y, F j y ∂(atom hu hc a : Measure _)) = ∫ x, v j x ∂μ :=
    integral_map (cube_meas hu hc a).aemeasurable (hF j).aestronglyMeasurable
  simp only [hk,Function.comp_apply,drop_atom]
  apply Tendsto.limUnder_eq
  refine (((hs.2.2.1 _ ht _ hv).mono_left hs.1).const_mul (φ (atom hu hc a))).congr fun n => ?_
  rw [expect_mul]
  apply congrArg (_ * ·)
  apply congrArg (expect _)
  funext p
  change _ = ∫ y, ∏ j ∈ t, F j (read j y) ∂(μ.map (cube U code (Fin.snoc a p)))
  rw [integral_map (cube_meas hu hc _).aemeasurable h0.aestronglyMeasurable]
  simp only [values,row,v,read_cube]

end Dynamics.JointRotation.Join.Ordered
