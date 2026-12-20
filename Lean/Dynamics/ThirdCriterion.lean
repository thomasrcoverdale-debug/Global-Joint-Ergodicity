import Dynamics.ThirdFocus

/-! Common endpoint for the two principal conclusions. It is enough to
construct local approximations for the retained coordinates of a reduced
obstruction on a compact coded system, under countable absolute continuity. -/
open Filter MeasureTheory Topology Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation
open Join Diagonal Offset Convergence
set_option synthInstance.maxSize 1024
variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}

/-- The unresolved input is only required on the active coordinates of
a least obstruction. No assumption is made on other systems. -/
def RetainedConstruction (ι : Type) [Fintype ι] : Prop :=
  ∀ {Y : Type} (V : ι → Equiv.Perm Y), (∀ i j, Commute (V i) (V j)) →
    ∀ (ν : Measure (Model V 1)) [IsProbabilityMeasure ν], (∀ i, Ergodic (coded V i) ν) →
    ∀ r : ℕ → Times ι → ℝ, (∀ n, Law (r n)) → CountableAC r →
      PairTests ν (coded V) r → PureTests ν (coded V) r →
      ∀ o : Obstruction ν (coded V) r, o.Reduced → o.Located

theorem RetainedConstruction.offsets (construct : RetainedConstruction ι)
    (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (co : ∀ i j, Commute (U i) (U j)) {f : ι → X → ℂ}
    (hf : ∀ i, Measurable (f i)) (hb : ∀ i x, ‖f i x‖ ≤ 1) :
    ∃ ψ : TorusHom ι, ∀ r : ℕ → Times ι → ℝ, (∀ n, Law (r n)) → CountableAC r →
      Flat (torusTest ψ).observe r (torusTest ψ).law →
        Good μ r U f ∧ ∀ i b, Good μ r U (diff (U i) f b) := by
  let v : Tests ι X := Sum.elim f f
  have bv (j) (x) : ‖v j x‖ ≤ 1 := by cases j <;> exact hb _ x
  have mv (j) : BM (v j) := by cases j <;> exact ⟨hf _,1,zero_le_one,hb _⟩
  have hu i := Pres.of_ergodic (he i) (hi i)
  have hm := enc_meas hu mv bv
  let ν := μ.map (encode U bv)
  haveI : IsProbabilityMeasure ν := isProbabilityMeasure_map hm.aemeasurable
  have ee (j) : Ergodic (coded U j) ν := coded_ergodic hm (he j)
  have ii (j) : Measurable ⇑(coded U j)⁻¹ := (coded_inv_cont j).measurable
  have pr j := Pres.of_ergodic (ee j) (ii j)
  haveI : Fact ((1 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  haveI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  haveI : Fact ((1 : ENNReal) ≤ 2) := ⟨by norm_num⟩
  obtain ⟨ψ,hψ⟩ := system_tests ee ii (coded_commute co)
  refine ⟨ψ,fun r hr ac flat => ?_⟩
  obtain ⟨pair,pure⟩ := hψ r hr ac flat
  have ord := ordinary_of_retained hr ac ee ii (coded_commute co) pair pure
    (construct U co ν ee r hr ac pair pure)
  let g : ι → Model U 1 → ℂ := fun j => sensor (Sum.inl j)
  have bg (j) (x) : ‖g j x‖ ≤ 1 := by
    simpa only [g,sensor,dist_zero_right] using (Metric.mem_closedBall.mp (x (Sum.inl j) 1).property)
  have mg (j) : Measurable (g j) := (sensor_cont _).measurable
  have pull (F : ι → Model U 1 → ℂ) (m : ∀ j, Measurable (F j)) (b : ∀ j x, ‖F j x‖ ≤ 1) :
      Good μ r U (fun j => F j ∘ encode U bv) := by
    apply (show Tendsto (fun n => err ν (r n) (coded U) F) atTop (𝓝 0) from ord F m b).congr
    exact fun n => coded_err hm pr (fun j => ⟨m j,1,zero_le_one,b j⟩) (hr n)
  refine ⟨pull g mg bg,fun i b => ?_⟩
  have eq : (fun j => diff (coded U i) g b j ∘ encode U bv) = diff (U i) f b := by
    funext j x
    simp only [Function.comp_apply,diff,coded_iter]
    rfl
  rw [← eq]
  exact pull _ (fun j => (diff_bm (pr i) mg bg b j).1) (diff_bound _ bg b)

theorem RetainedConstruction.criterion (hl : ∀ n, Law (ρ n)) (construct : RetainedConstruction ι) :
    Global ρ ↔ Cancels ρ := by
  refine ⟨necessity,?_⟩
  intro hc Y _ ν _ V he hi co f hf hb
  obtain ⟨ψ,hψ⟩ := RetainedConstruction.offsets construct he hi co hf hb
  exact (hψ ρ hl (countableAC_of_cancel hl hc) ((torusRotation ψ).flat hl hc)).1.sq
    hl (fun j => Pres.of_ergodic (he j) (hi j)) (fun i => ⟨hf i,1,zero_le_one,hb i⟩)

theorem RetainedConstruction.uniform (hl : ∀ n, Law (ρ n)) (ac : CountableAC ρ)
    (construct : RetainedConstruction ι)
    (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (co : ∀ i j, Commute (U i) (U j)) : UniformReduction μ U ρ := by
  have hu j := Pres.of_ergodic (he j) (hi j)
  refine Reduction.full ?_ hu
  intro g hg bg ε hε
  refine weighted_telescope hl hu hg (fun i => project_meas μ U _) bg
    (fun i => project_bound μ U _) ?_ ε hε
  intro v hv bv i eq δ hδ
  have ho : OffKronecker μ (U i) (v i) := by rw [eq]; exact residual i (hg i) (bg i)
  obtain ⟨ψ,hψ⟩ := RetainedConstruction.offsets construct he hi co hv bv
  refine weighted_of_rotations (F := tensor U v) hl ac torusRotation ψ
    (tensor_measurable (fun j => (he j).toMeasurePreserving.measurable) hi hv)
    (tensor_bound bv) ?_ δ hδ
  intro r hr ar fr
  exact energy_limit hr hu (hu i) (co i) hv bv ((hψ r hr ar fr).2 i) i
    (ho.spectrum (hu i) ⟨hv i,1,zero_le_one,bv i⟩).dispersed

theorem RetainedConstruction.theorem_B (ac : CountableAC ρ) (hl : ∀ n, Law (ρ n))
    (construct : RetainedConstruction ι) (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (co : ∀ i j, Commute (U i) (U j)) :
    UniformReduction μ U ρ ∧ ∀ (C : ℝ) (l : ℕ → Times ι → ℂ), 0 ≤ C →
      (∀ n m, ‖l n m‖ ≤ C * ρ n m) →
      (WeakTest μ U l ↔ StrongTest μ U l) ∧ (StrongTest μ U l ↔ FourierTest μ U l) := by
  have red := RetainedConstruction.uniform hl ac construct he hi co
  exact ⟨red,fun C _ hc hd => tests_of_uniform red (C := C) (fun n => ⟨hl n,hc,hd n⟩) he hi co⟩

end Dynamics.JointRotation
