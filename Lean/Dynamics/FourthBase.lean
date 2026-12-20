import Dynamics.FourthRotation

/-! The local parameter map is fixed before selecting the supporting law.
Only the conditional joint state kernels depend on that law. -/
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Obstruction
open Diagonal Ordered Ordered.Regression
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1250000

variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}
  {o : Obstruction μ U ρ}

def Prepared (o : Obstruction μ U ρ) (d : Model U o.R → ℕ → Bool)
    (κ : Kernel (ℕ → Bool) (Model U o.R)) : Prop :=
  ∀ θ : ProbabilityMeasure (Slots ι → Model U o.R),
    Occurs (fun n => twice (ρ n)) o.u o.graphs θ →
    tensorValue (fun j : o.s => sensor j.val) (keep o.s θ) ≠ 0 →
    ∃ (ξ : Kernel (o.s → ℕ → Bool) (o.s → Model U o.R)) (_ : IsMarkovKernel ξ),
      RotationData (keep o.s θ) (μ.map (encode U o.hb)) d
        (fun j : o.s => sensor j.val) κ ξ

theorem Reduced.prepare (h : o.Reduced) (hl : ∀ n, Law (ρ n))
    (he : ∀ j, Ergodic (U j) μ) (co : ∀ i j, Commute (U i) (U j)) :
    ∃ (d : Model U o.R → ℕ → Bool) (κ : Kernel (ℕ → Bool) (Model U o.R))
        (_ : IsMarkovKernel κ), o.Prepared d κ := by
  letI : CompactSpace (Metric.closedBall (0:ℂ) o.R) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  haveI : IsProbabilityMeasure (μ.map (encode U o.hb)) := isProbabilityMeasure_map o.hc.aemeasurable
  haveI : Nonempty (Model U o.R) := ⟨(ae_of_all (μ.map (encode U o.hb)) fun _ => trivial).exists.choose⟩
  obtain ⟨V,ev,iv,_,eq,hc⟩ := h.centered he co
  obtain ⟨d,hd⟩ := exists_factorCode (μ.map (encode U o.hb)) (eigenField_le (μ.map (encode U o.hb)) V)
  refine ⟨d,cells (μ.map (encode U o.hb)) d,inferInstance,?_⟩
  intro θ occ hn
  have ho : Occurs (fun n => twice (ρ n)) o.u (pointLaw o.hu o.hc) θ := occ
  obtain ⟨i⟩ : Nonempty ι := by cases o.i <;> exact ⟨by assumption⟩
  have proper : ProperProjections (keep o.s θ) (μ.map (encode U o.hb)) V := by
    apply properProjections_keep
    intro t ht f hf bf
    exact ho.proper_factor_project o.minimal ht hl co i i
      (Pres.of_ergodic (ev i) (iv i)) (eq i) hf bf
  have eq1 (k : ι) (x : X) : encode U o.hb (U k x) = V k (encode U o.hb x) := by
    simpa only [zpow_one] using (eq k 1 x).symm
  have link := ho.rotation_code_keep he co eq1 hd o.s
  have bd (j : o.s) (y : Model U o.R) : ‖sensor j.val y‖ ≤ 1 := by
    apply le_trans _ h.unit.le
    simpa only [sensor,dist_zero_right] using Metric.mem_closedBall.mp (y j.val 1).property
  exact ⟨_,cells.markov,proper.rotation (Sides.keep ho.marginal o.s) hd link
    (fun j => (sensor_cont _).measurable) bd (fun j => hc _ j.property) hn⟩

/-- One law, one code and one family of cell laws serve every prefix length. -/
theorem Reduced.selection (h : o.Reduced) (hl : ∀ n, Law (ρ n))
    (he : ∀ j, Ergodic (U j) μ) (co : ∀ i j, Commute (U i) (U j)) :
    ∃ (θ : ProbabilityMeasure (Slots ι → Model U o.R))
        (d : Model U o.R → ℕ → Bool) (κ : Kernel (ℕ → Bool) (Model U o.R))
        (ξ : Kernel (o.s → ℕ → Bool) (o.s → Model U o.R))
        (_ : IsMarkovKernel κ) (_ : IsMarkovKernel ξ),
      Occurs (fun n => twice (ρ n)) o.u o.graphs θ ∧
      tensorValue (fun j : o.s => sensor j.val) (keep o.s θ) ≠ 0 ∧
      RotationData (keep o.s θ) (μ.map (encode U o.hb)) d
        (fun j : o.s => sensor j.val) κ ξ ∧
      ∀ m : ℕ, ∃ (η : Label ι (Model U o.R) m)
          (γ : ProbabilityMeasure (o.s → Cube ι (Model U o.R) m)),
        PrefixLift o.hu o.hc (shiftAction o.hb U) o.s θ η γ := by
  obtain ⟨d,κ,hκ,hp⟩ := h.prepare hl he co
  obtain ⟨θ,occ,hn,hs⟩ := o.selection_lifted hl co
  obtain ⟨ξ,hξ,hf⟩ := hp θ occ hn
  exact ⟨θ,d,κ,ξ,hκ,hξ,occ,hn,hf,hs⟩

end Dynamics.JointRotation.Join.Obstruction
