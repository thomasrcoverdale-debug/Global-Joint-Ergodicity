import Dynamics.FourthBase
import Dynamics.ThirdCriterion

/-! A finite expansion at one supporting law suffices. The individual
summands may use different spaces and different laws for the same layout.
Only terms of positive upper mean norm require score covers. -/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation
open Diagonal Offset
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1100000

namespace Join

variable {ι I K : Type} [Fintype I] [MeasurableSpace K] {ρ : ℕ → Times ι → ℝ}
  {g : PairTimes ι → ProbabilityMeasure (I → K)} {k : ProbabilityMeasure (I → K)}
  {f : I → K → ℂ}

/-- Each summand can choose its own probability space. The observable
in each slot must be fixed across layouts. -/
def ProductScore (I : Type) [Fintype I] (H : PairTimes ι → ℂ) : Prop :=
  ∃ (Y : Type) (_ : MeasurableSpace Y) (ν : PairTimes ι → ProbabilityMeasure (I → Y))
      (ψ : I → Y → ℂ), (∀ i, BM (ψ i)) ∧ ∀ a, H a = tensorValue ψ (ν a)

theorem ProductScore.bound {H : PairTimes ι → ℂ} (h : ProductScore I H) :
    ∃ C : ℝ, ∀ a, ‖H a‖ ≤ C := by
  obtain ⟨Y,_,ν,ψ,hψ,eq⟩ := h
  choose C _ hC using fun i => (hψ i).2
  refine ⟨∏ i, C i,fun a => ?_⟩
  have bd (y : I → Y) : ‖∏ i, ψ i (y i)‖ ≤ ∏ i, C i := by
    rw [norm_prod]
    exact prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hC i _)
  rw [eq]
  simpa [tensorValue] using norm_integral_le_of_norm_le_const (ae_of_all (ν a).toMeasure bd)

/-- A single approximation at the precision dictated by the signal.
No extension maps between the summands are required. -/
def FiniteExpansion (ρ : ℕ → Times ι → ℝ) (g : PairTimes ι → ProbabilityMeasure (I → K))
    (k : ProbabilityMeasure (I → K)) (f : I → K → ℂ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (z : J → PairTimes ι → ℂ),
    (∀ j, ProductScore I (z j)) ∧
    (∀ a, ‖(∑ j, z j a) - tensorValue f (g a)‖ ≤ ‖tensorValue f k‖ / 4) ∧
    ∀ j, Joint.Strip.Positive (fun n => Joint.Strip.mean (twice (ρ n)) (fun a => ‖z j a‖)) →
      ∀ ε > 0, ScoreCover (z j) ε

theorem FiniteExpansion.witness [Fintype ι] [TopologicalSpace K] [BorelSpace K]
    [SecondCountableTopology K] [CompactSpace K] {u : Ultrafilter ℕ}
    (h : FiniteExpansion ρ g k f) (hl : ∀ n, Law (ρ n))
    (hu : (u : Filter ℕ) ≤ atTop) (occ : Occurs (fun n => twice (ρ n)) u g k)
    (hc : ∀ i, Continuous (f i)) (hn : tensorValue f k ≠ 0) :
    LocalWitness ρ := by
  obtain ⟨J,_,z,terms,err,cover⟩ := h
  have hq n := double_prob (q := ρ n) (hl n)
  have ct : Continuous (tensorValue f) := continuous_law_test (continuous_finset_prod _
    fun i _ => (hc i).comp (continuous_apply i))
  obtain ⟨c,hc',he⟩ := occ.robust hq ct.continuousAt hn
  choose B hb using fun j => (terms j).bound
  have bd (a) : ‖∑ j, z j a‖ ≤ ∑ j, B j :=
    (norm_sum_le _ _).trans (sum_le_sum fun j _ => hb j a)
  have ht : 0 < ‖tensorValue f k‖ / 4 := div_pos (norm_pos_iff.mpr hn) (by norm_num)
  have pos := positive_mean_norm hq bd ht
    ⟨c,hc',(he.frequently.filter_mono hu).mono fun _ ha => ha _ err⟩
  obtain ⟨j,_,signal⟩ := fixed_term_of_sum hq univ z (fun j => (terms j).bound) pos
  exact (rotation_of_score_cover hl signal (cover j signal)).toLocalWitness hl

section Costs
variable {m : Measure K} {ν : ProbabilityMeasure (I → K)}
  {F : I → K → ℂ} {B : I → ℝ}

private theorem partial_cost (h : Sides m ν) (hF : ∀ i, BM (F i))
    (bF : ∀ i x, ‖F i x‖ ≤ B i) (s : Finset I)
    (hf : ∀ i, BM (f i)) (bf : ∀ i x, ‖f i x‖ ≤ B i)
    (same : ∀ i ∉ s, f i = F i) :
    ‖tensorValue f ν - tensorValue F ν‖ ≤
      ∑ i ∈ s, (∏ l ∈ univ.erase i, B l) * ∫ x, ‖f i x - F i x‖ ∂m := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    have eq : f = F := funext fun i => same i (by simp)
    simp [eq]
  | @insert i s hi ih =>
    have b (j) (x) : ‖Function.update f i (F i) j x‖ ≤ B j := by
      by_cases e : j = i
      · rw [e,Function.update_self]
        exact bF i x
      rw [Function.update_of_ne e]
      exact bf j x
    have eq (j) (hj : j ∉ s) : Function.update f i (F i) j = F j := by
      by_cases e : j = i
      · rw [e,Function.update_self]
      rw [Function.update_of_ne e]
      exact same j (by simp [e,hj])
    have rest := ih (bm_update hf i (hF i)) b eq
    rw [sum_insert hi]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (tensorValue (Function.update f i (F i)) ν)
      _).trans (add_le_add (h.err hf bf i (hF i)) (rest.trans_eq ?_))
    refine sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]

/-- The cost of changing a coordinate uses only bounds on the other
coordinates. The same estimate holds for every coupling of the marginals. -/
theorem Sides.tensor_cost (h : Sides m ν) (hf : ∀ i, BM (f i)) (hF : ∀ i, BM (F i))
    (bf : ∀ i x, ‖f i x‖ ≤ B i) (bF : ∀ i x, ‖F i x‖ ≤ B i) :
    ‖tensorValue f ν - tensorValue F ν‖ ≤
      ∑ i, (∏ l ∈ univ.erase i, B l) * ∫ x, ‖f i x - F i x‖ ∂m :=
  partial_cost h hF bF univ hf bf (fun i hi => (hi (mem_univ i)).elim)

private theorem integrable_prod {v : I → K → ℂ} (hv : ∀ i, BM (v i))
    (ν : ProbabilityMeasure (I → K)) :
    Integrable (fun y => ∏ i, v i (y i)) ν.toMeasure := by
  choose C hc bc using fun i => (hv i).2
  apply BM.int
  refine ⟨univ.measurable_prod fun i _ => (hv i).1.comp (measurable_pi_apply i),
    ∏ i, C i,prod_nonneg fun i _ => hc i,fun y => ?_⟩
  rw [norm_prod]
  exact prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => bc _ _

/-- A common space can be used when available. One finite table per
coordinate, with an explicit total error budget, suffices. The identity
for the original tensor is the only compatibility required of the lift. -/
theorem FiniteExpansion.of_table {L : Type} [MeasurableSpace L]
    {η : Measure L} {ω : PairTimes ι → ProbabilityMeasure (I → L)}
    (sides : ∀ a, Sides η (ω a)) (v : I → L → ℂ) (hv : ∀ i, BM (v i))
    (lift : ∀ a, tensorValue v (ω a) = tensorValue f (g a))
    {J : I → Type} [∀ i, Fintype (J i)] (ψ : ∀ i, J i → L → ℂ)
    (hψ : ∀ i j, BM (ψ i j)) (bv : ∀ i x, ‖v i x‖ ≤ B i)
    (bs : ∀ i x, ‖∑ j, ψ i j x‖ ≤ B i)
    (cost : (∑ i, (∏ l ∈ univ.erase i, B l) *
      ∫ x, ‖v i x - ∑ j, ψ i j x‖ ∂η) ≤ ‖tensorValue f k‖ / 4)
    (cover : ∀ w : ∀ i, J i, let H := fun a => tensorValue (fun i => ψ i (w i)) (ω a)
      Joint.Strip.Positive (fun n => Joint.Strip.mean (twice (ρ n)) (fun a => ‖H a‖)) →
        ∀ ε > 0, ScoreCover H ε) :
    FiniteExpansion ρ g k f := by
  let z (w : ∀ i, J i) (a) := tensorValue (fun i => ψ i (w i)) (ω a)
  refine ⟨(∀ i, J i),inferInstance,z,fun w =>
    ⟨L,inferInstance,ω,fun i => ψ i (w i),fun i => hψ i _,fun _ => rfl⟩,?_,cover⟩
  let S (i : I) (x : L) := ∑ j, ψ i j x
  have bm (i) : BM (S i) := by
    choose C hC hb using fun j => (hψ i j).2
    exact ⟨univ.measurable_sum (fun j _ => (hψ i j).1),∑ j, C j,
      sum_nonneg fun j _ => hC j,fun x =>
        (norm_sum_le _ _).trans (sum_le_sum fun j _ => hb j x)⟩
  intro a
  have eq : tensorValue S (ω a) = ∑ w, z w a := by
    unfold tensorValue S
    simp_rw [Fintype.prod_sum]
    exact integral_finset_sum _ fun w _ => integrable_prod (fun i => hψ i (w i)) _
  rw [← eq,← lift,norm_sub_rev]
  exact ((sides a).tensor_cost hv bm bv bs).trans cost

end Costs

namespace Obstruction
open Ordered Ordered.Regression

variable {X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X} {o : Obstruction μ U ρ}

/-- Only one supporting law and one finite expansion at its own precision
are needed. In particular, no rule choosing expansions measurably is assumed. -/
def FinitelyLocated (o : Obstruction μ U ρ) : Prop :=
  ∃ θ : ProbabilityMeasure (Slots ι → Model U o.R),
    Occurs (fun n => twice (ρ n)) o.u o.graphs θ ∧
    tensorValue (fun j : o.s => sensor j.val) (keep o.s θ) ≠ 0 ∧
    FiniteExpansion ρ (fun a => keep o.s (o.graphs a)) (keep o.s θ)
      (fun j : o.s => sensor j.val)

theorem FinitelyLocated.contradiction (h : o.FinitelyLocated) (hl : ∀ n, Law (ρ n))
    (ac : CountableAC ρ) : False := by
  letI : CompactSpace (Metric.closedBall (0:ℂ) o.R) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  obtain ⟨θ,occ,hn,expansion⟩ := h
  exact excludes_transport_ac hl ac
    (expansion.witness hl o.minimal.1 (occ.keep o.s) (fun _ => sensor_cont _) hn)

/-- One may use the rotation disintegration and ordered lifts at every
finite depth to construct the expansion. No consistency of the spaces
used in the resulting terms is needed. -/
theorem Reduced.finitelyLocated (h : o.Reduced) (hl : ∀ n, Law (ρ n))
    (he : ∀ j, Ergodic (U j) μ) (co : ∀ i j, Commute (U i) (U j))
    (make : ∀ (θ : ProbabilityMeasure (Slots ι → Model U o.R))
        (d : Model U o.R → ℕ → Bool) (κ : Kernel (ℕ → Bool) (Model U o.R))
        (ξ : Kernel (o.s → ℕ → Bool) (o.s → Model U o.R))
        [IsMarkovKernel κ] [IsMarkovKernel ξ],
      Occurs (fun n => twice (ρ n)) o.u o.graphs θ →
      tensorValue (fun j : o.s => sensor j.val) (keep o.s θ) ≠ 0 →
      RotationData (keep o.s θ) (μ.map (encode U o.hb)) d
        (fun j : o.s => sensor j.val) κ ξ →
      (∀ m : ℕ, ∃ (η : Label ι (Model U o.R) m)
          (γ : ProbabilityMeasure (o.s → Cube ι (Model U o.R) m)),
        PrefixLift o.hu o.hc (shiftAction o.hb U) o.s θ η γ) →
      FiniteExpansion ρ (fun a => keep o.s (o.graphs a)) (keep o.s θ)
        (fun j : o.s => sensor j.val)) :
    o.FinitelyLocated := by
  obtain ⟨θ,d,κ,ξ,_,_,occ,hn,rot,lifts⟩ := h.selection hl he co
  exact ⟨θ,occ,hn,make θ d κ ξ occ hn rot lifts⟩

end Obstruction
end Join

open Join

/-- A sufficient construction for both the global criterion and the
uniform weighted reduction. It is required only for reduced compact
obstructions under the pair and eigenfunction tests. -/
def FiniteConstruction (ι : Type) [Fintype ι] : Prop :=
  ∀ {Y : Type} (V : ι → Equiv.Perm Y), (∀ i j, Commute (V i) (V j)) →
    ∀ (ν : Measure (Model V 1)) [IsProbabilityMeasure ν], (∀ i, Ergodic (coded V i) ν) →
    ∀ r : ℕ → Times ι → ℝ, (∀ n, Law (r n)) → CountableAC r →
      PairTests ν (coded V) r → PureTests ν (coded V) r →
      ∀ o : Obstruction ν (coded V) r, o.Reduced → o.FinitelyLocated

theorem FiniteConstruction.retained {ι : Type} [Fintype ι]
    (make : FiniteConstruction ι) : RetainedConstruction ι := by
  intro Y V co ν _ he r hl ac pair pure o h
  exact ((make V co ν he r hl ac pair pure o h).contradiction hl ac).elim

end Dynamics.JointRotation
