import Dynamics.ThirdCore
import Dynamics.ThirdRetained
import Dynamics.ThirdCenter

/-! The remaining construction can be confined to one supporting law,
on the least active set, with all sensors conditionally centered. -/
open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation
open Diagonal Join Offset Convergence
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 900000
variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}

omit [IsProbabilityMeasure μ] in
private theorem compact_family {R : ℝ} (unit : R = 1) {v : Tests ι X}
    {hb : ∀ j x, ‖v j x‖ ≤ R} (hm : Measurable (encode U hb))
    (he : ∀ i, Ergodic (U i) μ) (co : ∀ i j, Commute (U i) (U j)) :
    ∃ V : ι → Equiv.Perm (Model U R),
      (∀ i, Ergodic (V i) (μ.map (encode U hb))) ∧ (∀ i, Measurable ⇑(V i)⁻¹) ∧
      (∀ i j, Commute (V i) (V j)) ∧
      (∀ i (n : ℤ) x, (V i ^ n) (encode U hb x) = encode U hb ((U i ^ n) x)) := by
  subst R
  exact ⟨coded U,fun i => coded_ergodic hm (he i),fun i => (coded_inv_cont i).measurable,
    coded_commute co,coded_iter hb⟩

namespace Join.Obstruction

variable {o : Obstruction μ U ρ}

theorem Reduced.centered (h : o.Reduced) (he : ∀ i, Ergodic (U i) μ)
    (co : ∀ i j, Commute (U i) (U j)) :
    ∃ V : ι → Equiv.Perm (Model U o.R),
      (∀ i, Ergodic (V i) (μ.map (encode U o.hb))) ∧ (∀ i, Measurable ⇑(V i)⁻¹) ∧
      (∀ i j, Commute (V i) (V j)) ∧
      (∀ i (n : ℤ) x, (V i ^ n) (encode U o.hb x) = encode U o.hb ((U i ^ n) x)) ∧
      ∀ j ∈ o.s, (μ.map (encode U o.hb))[sensor j|eigenField (μ.map (encode U o.hb)) V]
        =ᵐ[μ.map (encode U o.hb)] 0 := by
  obtain ⟨V,ev,iv,cv,eq⟩ := compact_family h.unit o.hc he co
  refine ⟨V,ev,iv,cv,eq,?_⟩
  intro j hj
  obtain ⟨i⟩ : Nonempty ι := by cases j <;> exact ⟨by assumption⟩
  have ht : OffKronecker μ (U i) (sensor j ∘ encode U o.hb) := h.off j hj i
  apply ht.condExp_map_eq_zero (V := V) (o.hu i) o.hc i _ ev iv cv (sensor_cont j).measurable
  · intro y
    apply le_trans _ h.unit.le
    simpa only [sensor,dist_zero_right] using Metric.mem_closedBall.mp (y j 1).property
  · intro x
    simpa only [zpow_one] using (eq i 1 x).symm

/-- The only coordinates tested here are the retained coordinates.
The sampling law still lives on the full pair of time lattices. -/
def Located (o : Obstruction μ U ρ) : Prop :=
  ∃ θ : ProbabilityMeasure (Slots ι → Model U o.R),
    Occurs (fun n => twice (ρ n)) o.u o.graphs θ ∧
    tensorValue (fun j : o.s => sensor j.val) (keep o.s θ) ≠ 0 ∧
    LocalTerms ρ (fun p => keep o.s (o.graphs p)) (keep o.s θ)

theorem selection (o : Obstruction μ U ρ) :
    ∃ θ : ProbabilityMeasure (Slots ι → Model U o.R),
      Occurs (fun n => twice (ρ n)) o.u o.graphs θ ∧
      tensorValue (fun j : o.s => sensor j.val) (keep o.s θ) ≠ 0 := by
  obtain ⟨θ,occ,nz⟩ := o.nested.select o.test_cont o.test_nonzero
  exact ⟨θ,occ,by rw [keep_value o.s θ sensor sensor_cont]; exact nz⟩

theorem Located.witness (loc : o.Located) (hl : ∀ n, Law (ρ n)) : LocalWitness ρ := by
  letI : CompactSpace (Metric.closedBall (0:ℂ) o.R) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  haveI : IsProbabilityMeasure (μ.map (encode U o.hb)) := isProbabilityMeasure_map o.hc.aemeasurable
  obtain ⟨θ,occ,_,terms⟩ := loc
  have side : Sides (μ.map (encode U o.hb)) θ :=
    Occurs.marginal (hu := o.hu) (hc := o.hc) occ
  exact terms.witness hl o.minimal.1 (occ.keep o.s) (side.keep o.s)
    (fun p => Sides.keep (pointLaw.sides (hu := o.hu) (hc := o.hc) p) o.s)

end Join.Obstruction

/-- An exact reduction of the global test to tuples that are either
constant one or orthogonal to each individual Kronecker factor. -/
theorem criterion_off (hl : ∀ n, Law (ρ n)) :
    Global ρ ↔ Cancels ρ ∧ ∀ {Y : Type} [MeasurableSpace Y] (ν : Measure Y)
      [IsProbabilityMeasure ν] (V : ι → Equiv.Perm Y), (∀ i, Ergodic (V i) ν) →
      (∀ i, Measurable ⇑(V i)⁻¹) → (∀ i j, Commute (V i) (V j)) → OffTests ν V ρ := by
  refine ⟨fun h => ⟨necessity h,?_⟩,?_⟩
  · intro Y _ ν _ V he hi co f hf bf _
    exact ordinary_of_global hl h he hi co f hf bf
  rintro ⟨hc,tests⟩ Y _ ν _ V he hi co f hf bf
  have pair : PairTests ν V ρ := fun i j ne x y hx hy =>
    ((pair_spectra ν V he hi co i j ne x y hx hy).limit hl hc).2
  have pure := pure_of_control hl (μ := ν) (U := V) (fun z _ => hc z) he hi
  exact (ordinary_of_off_tests hl he hi co pair pure (tests ν V he hi co) f hf bf).sq
    hl (fun j => Pres.of_ergodic (he j) (hi j)) (fun j => ⟨hf j,1,zero_le_one,bf j⟩)

theorem ordinary_of_retained (hl : ∀ n, Law (ρ n)) (ac : CountableAC ρ)
    (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (co : ∀ i j, Commute (U i) (U j)) (pair : PairTests μ U ρ) (pure : PureTests μ U ρ)
    (make : ∀ o : Obstruction μ U ρ, o.Reduced → o.Located) : Ordinary μ U ρ := by
  intro f hf bf
  have bm (i) : BM (f i) := ⟨hf i,1,zero_le_one,bf i⟩
  refine first_of_doubled hl he hi bm bf ?_
  by_contra bad
  obtain ⟨o,h⟩ := reduced_failure hl he hi co pair pure bm bad
  exact excludes_transport_ac hl ac ((make o h).witness hl)

theorem criterion_from_retained (hl : ∀ n, Law (ρ n))
    (make : ∀ {Y : Type} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
      (V : ι → Equiv.Perm Y), (∀ i, Ergodic (V i) ν) → (∀ i, Measurable ⇑(V i)⁻¹) →
      (∀ i j, Commute (V i) (V j)) → Cancels ρ → ∀ o : Obstruction ν V ρ,
        o.Reduced → o.Located) : Global ρ ↔ Cancels ρ := by
  refine ⟨necessity,?_⟩
  intro hc Y _ ν _ V he hi co f hf bf
  have pair : PairTests ν V ρ := fun i j ne x y hx hy =>
    ((pair_spectra ν V he hi co i j ne x y hx hy).limit hl hc).2
  have pure := pure_of_control hl (μ := ν) (U := V) (fun z _ => hc z) he hi
  exact (ordinary_of_retained hl (countableAC_of_cancel hl hc) he hi co pair pure
    (make ν V he hi co hc) f hf bf).sq hl (fun j => Pres.of_ergodic (he j) (hi j))
      (fun j => ⟨hf j,1,zero_le_one,bf j⟩)

end Dynamics.JointRotation
