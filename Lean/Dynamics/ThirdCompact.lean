import Dynamics.ThirdPower
import Dynamics.NextEquivalence

/-! The power test descends to the compact coding of a tuple. This allows
one countable family of rotation tests to be used for all its differences. -/
open Filter MeasureTheory Topology Finset
open scoped ComplexConjugate Classical
noncomputable section
namespace Dynamics.JointRotation
open Diagonal Join Offset Convergence
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 1024
variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}

omit [Fintype ι] [IsProbabilityMeasure μ] in
theorem Join.PowerSeparation.factor {Y : Type} [MeasurableSpace Y] {p : X → Y}
    {V : ι → Equiv.Perm Y} (h : PowerSeparation μ U) (hp : Measurable p)
    (hv : ∀ i, Pres (μ.map p) (V i)) (eq : ∀ i (m : ℤ) x, (V i ^ m) (p x) = p ((U i ^ m) x)) :
    PowerSeparation (μ.map p) V := by
  intro s big f hf bf d
  have same (i j) (a b : ℤ) :
      (∫ y, f j ((V i ^ a) y) * conj (f j ((V i ^ b) y)) ∂μ.map p) =
      ∫ x, f j (p ((U i ^ a) x)) * conj (f j (p ((U i ^ b) x))) ∂μ := by
    have hm : Measurable (fun y => f j ((V i ^ a) y) * conj (f j ((V i ^ b) y))) :=
      ((hf j).comp (hv i a).measurable).mul
      (Complex.continuous_conj.measurable.comp ((hf j).comp (hv i b).measurable))
    rw [integral_map hp.aemeasurable hm.aestronglyMeasurable]
    simp only [eq]
  have pull (j) (hj : j ∈ s) (i) : Dispersed μ (U i) (f j ∘ p) := by
    intro ε hε
    obtain ⟨q,hq,l⟩ := d j hj i ε hε
    exact ⟨q,hq,by simpa only [same,Function.comp_apply] using l⟩
  obtain ⟨i,n,c,l,r⟩ := h s big (fun j => f j ∘ p) (fun j => (hf j).comp hp)
    (fun j x => bf j (p x)) pull
  refine ⟨i,n,c,?_,r⟩
  intro j hj k
  have base := same i j 0 k
  simp only [zpow_zero,Equiv.Perm.one_apply] at base
  simp only [base,same]
  exact l j hj k

theorem Join.PowerSeparation.unweighted (h : PowerSeparation μ U)
    (hl : ∀ n, Law (ρ n)) (hc : Cancels ρ)
    (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (co : ∀ i j, Commute (U i) (U j)) (f : ι → X → ℂ) (hf : ∀ i, BM (f i)) :
    Tendsto (fun n => ∫ x, ‖average (ρ n) U f x - ∏ i, ∫ y, f i y ∂μ‖ ^ 2 ∂μ)
      atTop (𝓝 0) := by
  have pair : PairTests μ U ρ := fun i j ne x y hx hy =>
    ((pair_spectra μ U he hi co i j ne x y hx hy).limit hl hc).2
  have pure := pure_of_control hl (μ := μ) (U := U) (fun z _ => hc z) he hi
  have hu j := Pres.of_ergodic (he j) (hi j)
  choose c v _ hv bv eq using fun i => normalize_bm (hf i)
  have lim := h.ordinary hl he hi co pair pure v hv bv
  have e (n) : err μ (ρ n) U f = ‖∏ i, c i‖ * err μ (ρ n) U v := by
    have a (x) : average (ρ n) U f x = (∏ i, c i) * average (ρ n) U v x := by
      unfold average
      rw [← tsum_mul_left]
      apply tsum_congr
      intro m
      simp only [eq,Pi.smul_apply,smul_eq_mul,prod_mul_distrib]
      ring
    have b : target μ f = (∏ i, c i) * target μ v := by
      simp only [target,eq,Pi.smul_apply,smul_eq_mul,integral_const_mul,prod_mul_distrib]
    unfold err
    rw [← integral_const_mul]
    simp only [a,b,← mul_sub,norm_mul]
  apply Good.sq _ hl hu hf
  unfold Good
  simp_rw [e]
  unfold Good at lim
  simpa only [mul_zero] using lim.const_mul ‖∏ i, c i‖

theorem Join.PowerSeparation.tuple_offsets (h : PowerSeparation μ U)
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
  have sep := h.factor hm pr (coded_iter bv)
  have ord := sep.ordinary hr ee ii (coded_commute co) pair pure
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

theorem Join.PowerSeparation.uniform (hl : ∀ n, Law (ρ n)) (ac : CountableAC ρ)
    (h : PowerSeparation μ U)
    (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (co : ∀ i j, Commute (U i) (U j)) : UniformReduction μ U ρ := by
  have hu j := Pres.of_ergodic (he j) (hi j)
  refine Reduction.full ?_ hu
  intro g hg bg ε hε
  refine weighted_telescope hl hu hg (fun i => project_meas μ U _) bg
    (fun i => project_bound μ U _) ?_ ε hε
  intro v hv bv i eq δ hδ
  have ho : OffKronecker μ (U i) (v i) := by rw [eq]; exact residual i (hg i) (bg i)
  obtain ⟨ψ,hψ⟩ := h.tuple_offsets he hi co hv bv
  refine weighted_of_rotations (F := tensor U v) hl ac torusRotation ψ
    (tensor_measurable (fun j => (he j).toMeasurePreserving.measurable) hi hv)
    (tensor_bound bv) ?_ δ hδ
  intro r hr ar fr
  exact energy_limit hr hu (hu i) (co i) hv bv ((hψ r hr ar fr).2 i) i
    (ho.spectrum (hu i) ⟨hv i,1,zero_le_one,bv i⟩).dispersed

theorem Join.PowerSeparation.theorem_B (ac : CountableAC ρ) (hl : ∀ n, Law (ρ n))
    (h : PowerSeparation μ U) (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (co : ∀ i j, Commute (U i) (U j)) :
    UniformReduction μ U ρ ∧ ∀ (C : ℝ) (l : ℕ → Times ι → ℂ), 0 ≤ C →
      (∀ n m, ‖l n m‖ ≤ C * ρ n m) →
      (WeakTest μ U l ↔ StrongTest μ U l) ∧ (StrongTest μ U l ↔ FourierTest μ U l) := by
  have red := h.uniform hl ac he hi co
  exact ⟨red,fun C _ hc hd => tests_of_uniform red (C := C) (fun n => ⟨hl n,hc,hd n⟩) he hi co⟩

end Dynamics.JointRotation
