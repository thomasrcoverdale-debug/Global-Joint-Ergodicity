import Dynamics.JoinGraph
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Dynamics.JRotationBM
import Mathlib.MeasureTheory.Function.L2Space
import Dynamics.AdvanceFullWeights
import Dynamics.JEvents
import Dynamics.JFlagship
import Dynamics.JSpectrum
import Dynamics.AdvanceBridge
import Dynamics.AdvanceMarkedProjected
import Dynamics.JoinKron
import Dynamics.JoinShift
import Dynamics.AdvanceDifference

-- Source module Dynamics.AdvanceMarkedPairTests
section
/-! A countable family of bounded pair tests. The approximants need no
common pointwise bound because the two coordinates are treated in turn. -/

open MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation
open Join

variable {X ι : Type} [MeasurableSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ]
  {U : ι → Equiv.Perm X} {i j : ι ⊕ ι} {f g h : X → ℂ}

/-- One countable family dense in the L¹ distance on all bounded tests. -/
theorem dense_bounded_tests (μ : Measure X) [IsProbabilityMeasure μ]
    [TopologicalSpace.SeparableSpace (Lp ℂ 1 μ)] :
    ∃ G : ℕ → X → ℂ, (∀ n, BM (G n)) ∧
      ∀ f : X → ℂ, BM f → ∀ ε : ℝ, 0 < ε → ∃ n, (∫ x, ‖f x - G n x‖ ∂μ) < ε := by
  haveI := UniformSpace.secondCountable_of_separable (Lp ℂ 1 μ)
  let S := {v : Lp ℂ 1 μ | ∃ f : X → ℂ, BM f ∧ ⇑v =ᵐ[μ] f}
  haveI : Nonempty S := by
    refine ⟨⟨0,fun _ => 0,⟨measurable_const,0,le_rfl,fun _ => by simp⟩,?_⟩⟩
    exact Lp.coeFn_zero ℂ 1 μ
  obtain ⟨u,hu⟩ := TopologicalSpace.exists_dense_seq S
  choose G hG he using fun n => (u n).property
  refine ⟨G,hG,?_⟩
  intro f hf ε hε
  let F : Lp ℂ 1 μ := hf.int.toL1 f
  have hF : ⇑F =ᵐ[μ] f := Integrable.coeFn_toL1 _
  obtain ⟨n,hn⟩ := Metric.denseRange_iff.mp hu ⟨F,f,hf,hF⟩ ε hε
  refine ⟨n,?_⟩
  change dist F (u n).val < ε at hn
  rw [dist_eq_norm,L1.norm_def,
    ← integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable _)] at hn
  refine lt_of_eq_of_lt (integral_congr_ae ?_) hn
  filter_upwards [hF,he n,Lp.coeFn_sub F (u n).val] with x hx hy hz
  rw [hz,Pi.sub_apply,hx,hy]

private theorem centered_bound (hu : ∀ a, Pres μ (U a)) (i j : ι ⊕ ι)
    (hf : BM f) {C : ℝ} (hg : ∀ x, ‖g x‖ ≤ C) (p : PairTimes ι) :
    ‖centeredPair μ U i j f g p‖ ≤ (∫ x, ‖f x‖ ∂μ) * (2*C) := by
  let T : X → X := ⇑(useMap U i ^ slot p i)
  let S : X → X := ⇑(useMap U j ^ slot p j)
  have hm : MeasurePreserving T μ μ := preserve hu i (slot p i)
  have hi : Integrable (fun x => ‖f (T x)‖ * C) μ :=
    (((hm.integrable_comp hf.1.aestronglyMeasurable).mpr hf.int).norm.mul_const C)
  have hg' : ‖∫ x, g x ∂μ‖ ≤ C := by
    simpa using norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all μ hg)
  have h1 : ‖∫ x, f (T x) * g (S x) ∂μ‖ ≤ (∫ x, ‖f x‖ ∂μ) * C := by
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← (preserve hu i).integral (slot p i) (fun x => ‖f x‖),← integral_mul_const]
    apply integral_mono_of_nonneg (ae_of_all μ fun x => norm_nonneg _) hi
    exact ae_of_all μ fun x => by
      change ‖f (T x) * g (S x)‖ ≤ ‖f (T x)‖ * C
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hg _) (norm_nonneg _)
  unfold centeredPair
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,show (∫ x, ‖f x‖ ∂μ) * (2*C) =
    (∫ x, ‖f x‖ ∂μ) * C + (∫ x, ‖f x‖ ∂μ) * C by ring]
  exact add_le_add h1 (mul_le_mul (norm_integral_le_integral_norm _) hg'
    (norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _))

private theorem centered_sub (hu : ∀ a, Pres μ (U a)) (i j : ι ⊕ ι)
    (hf : BM f) (hh : BM h) (hg : BM g) :
    centeredPair μ U i j (f-h) g =
      fun p => centeredPair μ U i j f g p - centeredPair μ U i j h g p := by
  funext p
  let T : X → X := ⇑(useMap U i ^ slot p i)
  let S : X → X := ⇑(useMap U j ^ slot p j)
  have hm : MeasurePreserving T μ μ := preserve hu i (slot p i)
  have hn : MeasurePreserving S μ μ := preserve hu j (slot p j)
  have prod (v : X → ℂ) (hv : BM v) : Integrable (fun x => v (T x) * g (S x)) μ := by
    obtain ⟨C,_,hc⟩ := hg.2
    refine (((hm.integrable_comp hv.1.aestronglyMeasurable).mpr hv.int).norm.mul_const C).mono'
      (((hv.1.comp hm.measurable).mul (hg.1.comp hn.measurable)).aestronglyMeasurable)
      (ae_of_all μ fun x => ?_)
    change ‖v (T x) * g (S x)‖ ≤ ‖v (T x)‖ * C
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hc _) (norm_nonneg _)
  simp only [centeredPair,Pi.sub_apply,sub_mul]
  rw [integral_sub (prod f hf) (prod h hh),integral_sub hf.int hh.int]
  ring

private theorem centered_swap (μ : Measure X) (U : ι → Equiv.Perm X)
    (i j : ι ⊕ ι) (f g : X → ℂ) :
    centeredPair μ U i j f g = centeredPair μ U j i g f := by
  funext p
  unfold centeredPair
  rw [mul_comm (∫ x, f x ∂μ)]
  congr 1
  exact integral_congr_ae (ae_of_all μ fun x => mul_comm _ _)

private theorem transfer_first
    (hu : ∀ a, Pres μ (U a)) (i j : ι ⊕ ι)
    {r : ℕ → Times ι → ℝ} (hl : ∀ t, Law (r t))
    {G : ℕ → X → ℂ} (hG : ∀ n, BM (G n))
    (dense : ∀ v : X → ℂ, BM v → ∀ ε : ℝ, 0 < ε → ∃ n, (∫ x, ‖v x - G n x‖ ∂μ) < ε)
    (hf : BM f) (hg : BM g)
    (lim : ∀ n, Tendsto (fun t => expect (twice (r t)) (centeredPair μ U i j (G n) g))
      atTop (𝓝 0)) :
    Tendsto (fun t => expect (twice (r t)) (centeredPair μ U i j f g)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨B,hB,hb⟩ := hg.2
  let C := B+1
  have hC : 0 < C := by unfold C; linarith
  have hc : ∀ x, ‖g x‖ ≤ C := fun x => (hb x).trans (le_add_of_nonneg_right zero_le_one)
  obtain ⟨n,hn⟩ := dense f hf (ε/2 / (2*C)) (by positivity)
  have he := (lt_div_iff₀ (by positivity : 0 < 2*C)).mp hn
  filter_upwards [Metric.tendsto_nhds.mp (lim n) (ε/2) (by positivity)] with t ht
  rw [dist_zero_right] at ht ⊢
  have hp := double_prob (q := r t) (hl t)
  have bound := (bounded_sum hp (centered_bound hu i j (hf.sub (hG n)) hc)).2
  rw [centered_sub hu i j hf (hG n) hg,expect_sub hp
    (centered_bound hu i j hf hc) (centered_bound hu i j (hG n) hc)] at bound
  exact (sub_le_iff_le_add.mp (norm_sub_norm_le _ _)).trans_lt
    ((add_lt_add (bound.trans_lt he) ht).trans_eq (add_halves ε))

/-- Pair convergence on a single countable family suffices for every
sampling sequence. Ergodicity and commutativity are unnecessary here. -/
theorem countable_pair_tests (μ : Measure X) [IsProbabilityMeasure μ]
    [TopologicalSpace.SeparableSpace (Lp ℂ 1 μ)] (hu : ∀ a, Pres μ (U a)) :
    ∃ G : ℕ → X → ℂ, (∀ n, BM (G n)) ∧ ∀ r : ℕ → Times ι → ℝ,
      (∀ t, Law (r t)) →
      (∀ i j : ι ⊕ ι, i ≠ j → ∀ m n : ℕ,
        Tendsto (fun t => expect (twice (r t)) (centeredPair μ U i j (G m) (G n)))
          atTop (𝓝 0)) → PairTests μ U r := by
  obtain ⟨G,hG,hd⟩ := dense_bounded_tests μ
  refine ⟨G,hG,?_⟩
  intro r hl ht i j hij f g hf hg
  apply transfer_first hu i j hl hG hd hf hg
  intro n
  rw [centered_swap μ U i j (G n) g]
  exact transfer_first hu j i hl hG hd hg (hG n) (fun m => ht j i hij.symm m n)

end Dynamics.JointRotation
end
end

-- Source module Dynamics.AdvanceSquareFrequencies
section
/-! # Countable sets of frequencies for the pure tests

Distinct eigenvalues of the Koopman isometry give orthogonal unit
vectors. Separability makes this family countable. For a probability
measure on a countably generated space the imported separability
instance supplies this hypothesis.
-/
open MeasureTheory Filter Set
open scoped InnerProductSpace ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation

/-- The circle point spectrum of a linear isometry on a separable Hilbert space. -/
theorem isometry_spectrum_countable {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [TopologicalSpace.SeparableSpace H] (V : H →ₗᵢ[ℂ] H) :
    Set.Countable {z : Circle | ∃ u : H, u ≠ 0 ∧ V u = (z : ℂ) • u} := by
  let S := {z : Circle | ∃ u : H, u ≠ 0 ∧ V u = (z : ℂ) • u}
  change S.Countable
  have unit (z : S) : ∃ u : H, ‖u‖ = 1 ∧ V u = (z.val : ℂ) • u := by
    obtain ⟨u,hu,e⟩ := z.property
    refine ⟨(↑‖u‖ : ℂ)⁻¹ • u,norm_smul_inv_norm (𝕜 := ℂ) hu,?_⟩
    rw [map_smul,e,smul_comm]
  choose u hu he using unit
  have orth (z w : S) (hne : z ≠ w) : ⟪u z,u w⟫_ℂ = 0 := by
    have h := V.inner_map_map (u z) (u w)
    rw [he,he,inner_smul_left,inner_smul_right,← Circle.coe_inv_eq_conj,
      ← mul_assoc,← Circle.coe_mul] at h
    by_contra h0
    have e : ((z.val⁻¹ * w.val : Circle) : ℂ) = 1 :=
      mul_right_cancel₀ h0 (h.trans (one_mul _).symm)
    exact hne (Subtype.ext (inv_mul_eq_one.mp (Circle.coe_injective
      (e.trans Circle.coe_one.symm))))
  refine Set.countable_coe_iff.mp ?_
  refine Pairwise.countable_of_isOpen_disjoint
    (s := fun i => Metric.ball (u i) (1 / 2)) ?_ (fun _ => Metric.isOpen_ball)
    (fun i => ⟨u i,Metric.mem_ball_self (by norm_num)⟩)
  intro i j hij
  apply Metric.ball_disjoint_ball
  have h := norm_inner_le_norm (𝕜 := ℂ) (u i) (u i - u j)
  rw [inner_sub_right,orth i j hij,sub_zero,inner_self_eq_norm_sq_to_K,hu,one_mul] at h
  rw [dist_eq_norm]
  norm_num at h ⊢
  exact h

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {T : Equiv.Perm X}

/-- Countability of all frequencies witnessed by nonzero bounded
measurable eigenfunctions. Only the one-step relation is needed. -/
theorem eigenvalues_countable (ht : Pres μ T)
    [TopologicalSpace.SeparableSpace (Lp ℂ 2 μ)] :
    Set.Countable {z : Circle | ∃ f : X → ℂ, BM f ∧ ¬ (f =ᵐ[μ] (fun _ => (0 : ℂ))) ∧
      ∀ n : ℤ, ∀ᵐ x ∂μ, f ((T ^ n) x) = (z : ℂ)^n * f x} := by
  let V : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ := Lp.compMeasurePreservingₗᵢ ℂ _ (ht 1)
  refine (isometry_spectrum_countable V).mono ?_
  rintro z ⟨f,⟨mf,C,_,hf⟩,nf,ef⟩
  have h : MemLp f 2 μ := MemLp.of_bound mf.aestronglyMeasurable C (ae_of_all μ hf)
  let u := h.toLp f
  refine ⟨u,?_,?_⟩
  · intro e
    apply nf
    have eu : (u : X → ℂ) =ᵐ[μ] f := h.coeFn_toLp
    rw [e] at eu
    exact eu.symm.trans (Lp.coeFn_zero ℂ 2 μ)
  · apply Lp.ext
    refine (Lp.coeFn_compMeasurePreserving u (ht 1)).trans
      (((ht 1).quasiMeasurePreserving.ae_eq_comp h.coeFn_toLp).trans
        (EventuallyEq.trans ?_ (Lp.coeFn_smul (z : ℂ) u).symm))
    filter_upwards [ef 1,h.coeFn_toLp] with x hx ex
    change f ((T ^ (1 : ℤ)) x) = (z : ℂ) * h.toLp f x
    rw [hx,zpow_one,ex]

end Dynamics.JointRotation
end
end

-- Source module Dynamics.AdvanceWeightHaar
section
/-! # Haar second moment for countably many distinct frequencies -/
noncomputable section
open Filter Topology MeasureTheory Finset
open scoped ComplexConjugate Classical
namespace Dynamics.JointRotation.Offset

variable {ι : Type} [Fintype ι]

def frequencyMap (ξ : ℕ → ι → Circle) : TorusHom ι where
  toFun x j := ∏ i, (ξ j i) ^ (x.toAdd i)
  map_one' := by ext; simp
  map_mul' x y := by
    funext j
    simp only [toAdd_mul, Pi.add_apply, zpow_add, prod_mul_distrib, Pi.mul_apply]

variable {ξ : ℕ → ι → Circle}
abbrev freqTest (ξ : ℕ → ι → Circle) := torusTest (frequencyMap ξ)

def coord (ξ : ℕ → ι → Circle) (j : ℕ) : C((freqTest ξ).space, ℂ) where
  toFun x := ((show ↥(frequencyMap ξ).range.topologicalClosure from x).val j : ℂ)
  continuous_toFun :=
    continuous_subtype_val.comp ((continuous_apply j).comp
      (continuous_subtype_val (p := fun x => x ∈ (frequencyMap ξ).range.topologicalClosure)))

theorem coord_norm (ξ : ℕ → ι → Circle) (j : ℕ) (x : (freqTest ξ).space) :
    ‖coord ξ j x‖ = 1 := Circle.norm_coe _

theorem coord_phase (ξ : ℕ → ι → Circle) (j : ℕ) (x : Times ι) :
    coord ξ j ((freqTest ξ).observe x) = phase (ξ j) x := by
  change Circle.coeHom (∏ i, (ξ j i) ^ (x i)) = _
  rw [map_prod]
  exact prod_congr rfl fun _ _ => coe_pow _ _

private theorem coord_ne (hi : Function.Injective ξ) {i j : ℕ} (hne : i ≠ j) :
    ∃ a, coord ξ i a ≠ coord ξ j a := by
  obtain ⟨k,hk⟩ := Function.ne_iff.mp (show ξ i ≠ ξ j from fun h => hne (hi h))
  let x : Times ι := Pi.single k (1 : ℤ)
  have eq (l : ℕ) : coord ξ l ((freqTest ξ).observe x) = (ξ l k : ℂ) := by
    rw [coord_phase, phase, prod_eq_single k]
    · simp [x]
    · intro i _ hi
      simp [x, hi]
    · simp
  exact ⟨(freqTest ξ).observe x, by rw [eq, eq]; exact fun e => hk (Subtype.ext e)⟩

private theorem coord_orthogonal (hi : Function.Injective ξ) {i j : ℕ} (hne : i ≠ j) :
    (∫ x, coord ξ i x * conj (coord ξ j x) ∂(freqTest ξ).law) = 0 := by
  let K := (freqTest ξ).space
  letI : CommGroup K := inferInstanceAs (CommGroup (frequencyMap ξ).range.topologicalClosure)
  letI : IsTopologicalGroup K :=
    inferInstanceAs (IsTopologicalGroup (frequencyMap ξ).range.topologicalClosure)
  let m : Measure K := (freqTest ξ).law
  letI : m.IsMulLeftInvariant := by
    unfold m freqTest torusTest
    dsimp only
    infer_instance
  obtain ⟨a,ha⟩ := coord_ne hi hne
  let r := coord ξ i a * conj (coord ξ j a)
  have hr : r ≠ 1 := by
    intro h
    have hu : conj (coord ξ j a) * coord ξ j a = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, coord_norm]; norm_num
    apply ha
    calc
      _ = r * coord ξ j a := by rw [show r = _ from rfl, mul_assoc, hu, mul_one]
      _ = coord ξ j a := by rw [h, one_mul]
  have shift (l : ℕ) (x : K) : coord ξ l ((show K from a) * x) =
      coord ξ l a * coord ξ l x := Circle.coe_mul _ _
  have e := integral_mul_left_eq_self (μ := m)
    (fun x : K => coord ξ i x * conj (coord ξ j x)) (show K from a)
  have eq (x : K) : coord ξ i ((show K from a) * x) * conj (coord ξ j ((show K from a) * x)) =
      r * (coord ξ i x * conj (coord ξ j x)) := by
    rw [shift, shift, map_mul]
    unfold r
    ring
  simp_rw [eq, integral_const_mul] at e
  by_contra hn
  exact hr (mul_right_cancel₀ hn (e.trans (one_mul _).symm))

def waveRow (ξ : ℕ → ι → Circle) (z : ℕ → ℂ) (N : ℕ) : C((freqTest ξ).space, ℂ) :=
  ⟨fun x => ∑ i ∈ range N, z i * coord ξ i x,
    continuous_finset_sum _ fun i _ => continuous_const.mul (coord ξ i).continuous⟩

theorem row_bound {z : ℕ → ℂ} (hz : ∀ i, ‖z i‖ = 1) (N : ℕ) (x : (freqTest ξ).space) :
    ‖waveRow ξ z N x‖ ≤ (N : ℝ) := by
  change ‖∑ i ∈ range N, z i * coord ξ i x‖ ≤ _
  apply (norm_sum_le _ _).trans
  simp only [norm_mul, hz, coord_norm, one_mul, sum_const, card_range, nsmul_eq_mul, mul_one]
  exact le_rfl

/-- Distinct characters have exactly the diagonal second moment, even for
complex coefficients of arbitrary phase. -/
theorem row_second (hi : Function.Injective ξ) {z : ℕ → ℂ} (hz : ∀ i, ‖z i‖ = 1) (N : ℕ) :
    (∫ x, ‖waveRow ξ z N x‖^2 ∂(freqTest ξ).law) = (N : ℝ) := by
  let V i (x : (freqTest ξ).space) := z i * coord ξ i x
  let B i j x := V i x * conj (V j x)
  let m := (freqTest ξ).law
  have vc i : Continuous (V i) := continuous_const.mul (coord ξ i).continuous
  have bi i j : Integrable (B i j) m :=
    ((vc i).mul (Complex.continuous_conj.comp (vc j))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have cross i j : (∫ x, B i j x ∂m) = if i = j then (1 : ℂ) else 0 := by
    by_cases he : i = j
    · subst j
      simp only [B, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp [V, norm_mul, hz, coord_norm, m]
    rw [if_neg he]
    have e (x) : B i j x = z i * conj (z j) * (coord ξ i x * conj (coord ξ j x)) := by
      unfold B V
      rw [map_mul]
      ring
    simp_rw [e, integral_const_mul, m, coord_orthogonal hi he, mul_zero]
  have ex x : ((‖waveRow ξ z N x‖^2 : ℝ) : ℂ) =
      ∑ i ∈ range N, ∑ j ∈ range N, B i j x := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    change (∑ i ∈ range N, V i x) * conj (∑ i ∈ range N, V i x) = _
    rw [map_sum, sum_mul]
    simp only [mul_sum, B]
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [ex]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ fun j _ => bi i j)]
  simp_rw [fun i => integral_finset_sum (range N) (fun j _ => bi i j), cross]
  simp
  rw [filter_eq_self.mpr (fun _ hx => mem_range.mp hx), card_range]

end Dynamics.JointRotation.Offset
end
end

-- Source module Dynamics.AdvanceCountableControl
section
/-! Each small event is controlled by cancellation on a single countable
set. No metrizability of its original ambient compact groups is needed. -/
open MeasureTheory Topology Filter
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation
open Offset
variable {ι : Type} [Fintype ι] {ρ : ℕ → Times ι → ℝ}

def CancelsOn (E : Set (ι → Circle)) (ρ : ℕ → Times ι → ℝ) : Prop :=
  ∀ z ∈ E, z ≠ 1 → Tendsto (fun n => fourier (ρ n) z) atTop (𝓝 0)

theorem CancelsOn.restrict {E F : Set (ι → Circle)} (h : CancelsOn E ρ)
    (sub : F ⊆ E) : CancelsOn F ρ := fun z hz => h z (sub hz)

theorem pair_of_control (h : ∀ n, Law (ρ n)) (θ : (ι → Circle) × (ι → Circle))
    (hc : CancelsOn {θ.1,θ.2} ρ) (hne : θ ≠ 1) :
    Tendsto (fun n => expect (twice (ρ n)) (paired θ)) atTop (𝓝 0) := by
  have hp (n : ℕ) : expect (twice (ρ n)) (paired θ) =
      fourier (ρ n) θ.1 * fourier (ρ n) θ.2 :=
    product_expect (q := ρ n) (h n) (f := phase θ.1) (g := phase θ.2)
      (fun a => (phase_norm _ a).le) (fun a => (phase_norm _ a).le)
  simp_rw [hp]
  by_cases h1 : θ.1 = 1
  · have h2 : θ.2 ≠ 1 := fun he => hne (Prod.ext h1 he)
    simpa only [h1, fun n => fourier_one (h n), one_mul] using hc _ (by simp) h2
  by_cases h2 : θ.2 = 1
  · simpa only [h2, fun n => fourier_one (h n), mul_one] using hc _ (by simp) h1
  simpa using (hc _ (by simp) h1).mul (hc _ (by simp) h2)

section
variable {K : Type} [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] {a b : ι → K}

theorem control_poly (hd : DenseRange (walk a b)) {f : C(K,ℂ)} (hf : f ∈ harm K) :
    ∃ E : Set (ι → Circle), E.Countable ∧
      ∀ r : ℕ → Times ι → ℝ, (∀ n, Law (r n)) → CancelsOn E r →
        Tendsto (fun n => expect (twice (r n)) (fun p => f (walk a b p)))
          atTop (𝓝 (∫ x, f x ∂μ)) := by
  refine Submodule.span_induction (s := tones K) (p := fun g _ =>
    ∃ E : Set (ι → Circle), E.Countable ∧
      ∀ r : ℕ → Times ι → ℝ, (∀ n, Law (r n)) → CancelsOn E r →
        Tendsto (fun n => expect (twice (r n)) (fun p => g (walk a b p)))
          atTop (𝓝 (∫ x, g x ∂μ))) ?_ ?_ ?_ ?_ hf
  · intro f hf
    obtain ⟨χ,_,ef⟩ := hf
    refine ⟨{χ ∘ a,χ ∘ b},(Set.countable_singleton _).insert _,?_⟩
    intro r h hc
    have char (p) : f (walk a b p) = paired (χ ∘ a,χ ∘ b) p :=
      (ef _).trans (phase_walk _ _ _ _)
    by_cases hzero : (χ ∘ a,χ ∘ b) = 1
    · have hone : (f : K → ℂ) = fun _ => 1 := by
        apply hd.equalizer f.continuous continuous_const
        funext p
        change f (walk a b p) = 1
        rw [char,hzero]
        exact (show phase (1 : ι → Circle) p.1 * phase (1 : ι → Circle) p.2 = 1 by
          simp [phase_one])
      simp only [hone,expect,mul_one,← Complex.ofReal_tsum,
        fun n => (double_prob (q := r n) (h n)).2.tsum_eq]
      simp
    obtain ⟨z,hz⟩ : ∃ z, χ z ≠ 1 := by
      refine Classical.byContradiction fun he => hzero ?_
      have hall (x : K) : χ x = 1 := not_not.mp (fun hne => he ⟨x,hne⟩)
      exact Prod.ext (funext fun i => hall (a i)) (funext fun i => hall (b i))
    have ih : (∫ x, f x ∂μ) = 0 := by
      have e := integral_mul_left_eq_self (μ := μ) (fun x => (χ x : ℂ)) z
      simp only [map_mul,Circle.coe_mul,integral_const_mul] at e
      simp_rw [ef]
      refine Classical.byContradiction fun nz => ?_
      exact hz (Circle.coe_eq_one.mp (mul_right_cancel₀ nz (e.trans (one_mul _).symm)))
    rw [ih]
    simp_rw [char]
    exact pair_of_control h _ hc hzero
  · exact ⟨∅,Set.countable_empty,fun _ _ _ => by simp [expect]⟩
  · rintro u v _ _ ⟨S,hs,tu⟩ ⟨T,ht,tv⟩
    refine ⟨S ∪ T,hs.union ht,fun r h hc => ?_⟩
    have hu := tu r h (hc.restrict Set.subset_union_left)
    have hv := tv r h (hc.restrict Set.subset_union_right)
    simp only [ContinuousMap.add_apply,integral_add (compact_int u) (compact_int v)]
    refine (hu.add hv).congr ?_
    intro n
    simp only [expect, mul_add,(eval_sum h a b n u).tsum_add (eval_sum h a b n v)]
  · rintro t u _ ⟨S,hs,tu⟩
    refine ⟨S,hs,fun r h hc => ?_⟩
    simp only [ContinuousMap.smul_apply,smul_eq_mul,integral_const_mul]
    refine ((tu r h hc).const_mul t).congr ?_
    intro n
    change t * (∑' m, (twice (r n) m : ℂ) * u (walk a b m)) = _
    rw [← tsum_mul_left]
    apply tsum_congr
    intro m
    ring

theorem control_haar (hd : DenseRange (walk a b)) (sep : separates K) (f : C(K,ℂ)) :
    ∃ E : Set (ι → Circle), E.Countable ∧
      ∀ r : ℕ → Times ι → ℝ, (∀ n, Law (r n)) → CancelsOn E r →
        Tendsto (fun n => expect (twice (r n)) (fun p => f (walk a b p)))
          atTop (𝓝 (∫ x, f x ∂μ)) := by
  choose g hg he using fun n : ℕ => poly_dense sep f (1 / ((n:ℝ)+1)) (by positivity)
  choose S hs hm using fun n => control_poly (μ := μ) hd (hg n)
  refine ⟨⋃ n, S n,Set.countable_iUnion hs,fun r h hE => Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  obtain ⟨N,hN⟩ := exists_nat_one_div_lt (show 0 < ε / 3 by positivity)
  have hc := hE.restrict (Set.subset_iUnion S N)
  have hclose := (he N).trans hN
  have ht := Metric.tendsto_nhds.mp (hm N r h hc) (ε/3) (by positivity)
  filter_upwards [ht] with n hn
  have hb (x : K) : ‖f x - g N x‖ ≤ ε / 3 := ((f-g N).norm_coe_le_norm x).trans hclose.le
  have hi : dist (∫ x, g N x ∂μ) (∫ x, f x ∂μ) ≤ ε/3 := by
    rw [dist_comm,dist_eq_norm,←integral_sub (compact_int f) (compact_int (g N))]
    simpa using (norm_integral_le_of_norm_le_const (μ := μ) (f := fun x => f x - g N x)
      (ae_of_all _ hb))
  have hs : dist (expect (twice (r n)) fun m => f (walk a b m))
      (expect (twice (r n)) fun m => g N (walk a b m)) ≤ ε/3 := by
    rw [dist_eq_norm,expect,expect,←(eval_sum h a b n f).tsum_sub (eval_sum h a b n (g N))]
    simp only [←mul_sub]
    exact (bounded_sum (double_prob (q := r n) (h n))
      (f := fun m => f (walk a b m) - g N (walk a b m)) (fun m => hb _)).2
  exact (dist_triangle4 _ _ _ _).trans_lt
    (show dist (expect (twice (r n)) fun m => f (walk a b m))
      (expect (twice (r n)) fun m => g N (walk a b m)) +
      dist (expect (twice (r n)) fun m => g N (walk a b m)) (∫ x, g N x ∂μ) +
      dist (∫ x, g N x ∂μ) (∫ x, f x ∂μ) < ε from by linarith)


end
end Dynamics.JointRotation
end
end

-- Source module Dynamics.AdvancePureControl
section
/-! On a fixed system only the product of actual eigenvalue sets needs
to be tested. A vanishing eigenfunction can always be assigned frequency one. -/
open Filter MeasureTheory Topology Function
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation
variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {U : ι → Equiv.Perm X} {f : ι → X → ℂ} {ρ : ℕ → Times ι → ℝ}

def eigenSet (μ : Measure X) (T : Equiv.Perm X) : Set Circle :=
  insert 1 {z : Circle | ∃ g : X → ℂ, BM g ∧ ¬ (g =ᵐ[μ] (fun _ => (0:ℂ))) ∧
    ∀ n : ℤ, ∀ᵐ x ∂μ, g ((T ^ n) x) = (z : ℂ)^n * g x}

def eigenProduct (μ : Measure X) (U : ι → Equiv.Perm X) : Set (ι → Circle) :=
  {z | ∀ i, z i ∈ eigenSet μ (U i)}

omit [Fintype ι] [IsProbabilityMeasure μ] in
theorem Eigen.choose_actual {T : Equiv.Perm X} {g : X → ℂ} (h : Eigen μ T g) (ht : Pres μ T) :
    ∃ z ∈ eigenSet μ T, ∀ n : ℤ, ∀ᵐ x ∂μ, g ((T ^ n) x) = (z : ℂ)^n * g x := by
  by_cases hg : g =ᵐ[μ] (fun _ => (0:ℂ))
  · refine ⟨1,Set.mem_insert _ _,fun n => ?_⟩
    filter_upwards [hg,(ht n).quasiMeasurePreserving.tendsto_ae.eventually hg] with x hx hy
    simp only [hx,hy,mul_zero]
  obtain ⟨z,hz⟩ := h.2
  exact ⟨z,Or.inr ⟨g,h.1,hg,hz⟩,hz⟩

theorem good_actual (hl : ∀ n, Law (ρ n))
    (hF : CancelsOn (eigenProduct μ U) ρ)
    (hu : ∀ i, Pres μ (U i)) (he : ∀ i, Ergodic (U i) μ)
    (hf : ∀ i, Eigen μ (U i) (f i)) : Good μ ρ U f := by
  choose θ hmem hθ using fun i => (hf i).choose_actual (hu i)
  have ha : ∀ᵐ x ∂μ, ∀ i (k : ℤ), f i ((U i ^ k) x) = (θ i : ℂ)^k * f i x :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr (hθ i)
  have fac : ∀ᵐ x ∂μ, ∀ n, average (ρ n) U f x = fourier (ρ n) θ * ∏ i, f i x := by
    filter_upwards [ha] with x hx
    intro n
    unfold average fourier
    rw [← tsum_mul_right]
    refine tsum_congr fun m => ?_
    simp only [hx, Finset.prod_mul_distrib,mul_assoc]
  by_cases h : θ = 1
  · subst θ
    have hm : ∀ᵐ x ∂μ, ∀ i, f i x = ∫ y, f i y ∂μ :=
      ae_all_iff.mpr fun i => Eigen.trivial (he i) (hf i).1 (hθ i)
    have hz (n) : err μ (ρ n) U f = 0 := by
      unfold err
      apply integral_eq_zero_of_ae
      filter_upwards [fac,hm] with x hx hxm
      simp only [hx n,(hl n).fourier_one,one_mul,hxm,target,sub_self,norm_zero,Pi.zero_apply]
    unfold Good
    simp_rw [hz]
    exact tendsto_const_nhds
  · obtain ⟨j,hj⟩ := Function.ne_iff.mp h
    have ht : target μ f = 0 := Finset.prod_eq_zero (Finset.mem_univ j)
      (Eigen.zero_mean (hu j) hj (hθ j))
    choose B _ hb using fun i => (hf i).1.2
    have hb' n : err μ (ρ n) U f ≤ ‖fourier (ρ n) θ‖ * ∏ i, B i := by
      unfold err
      rw [ht]
      have hd : ∀ᵐ x ∂μ, ‖average (ρ n) U f x - 0‖ ≤ ‖fourier (ρ n) θ‖ * ∏ i, B i := by
        filter_upwards [fac] with x hx
        rw [sub_zero,hx,norm_mul,norm_prod]
        exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun _ _ => norm_nonneg _)
          (fun i _ => hb i _)) (norm_nonneg _)
      have hq := integral_mono_of_nonneg (μ := μ)
        (f := fun x => ‖average (ρ n) U f x - 0‖) (ae_of_all μ (fun _ => norm_nonneg _))
        (integrable_const _) hd
      simpa using hq
    refine squeeze_zero (fun n => err_ge μ _ U f) hb' ?_
    simpa using (hF θ hmem h).norm.mul_const (∏ i, B i)


theorem good_actual_approx (hl : ∀ n, Law (ρ n))
    (hF : CancelsOn (eigenProduct μ U) ρ)
    (hu : ∀ i, Pres μ (U i)) (he : ∀ i, Ergodic (U i) μ)
    (hf : ∀ i, Approx μ (U i) (f i)) : Good μ ρ U f := by
  classical
  suffices hh : ∀ S : Finset ι, ∀ y : ι → X → ℂ,
      (∀ i, Approx μ (U i) (y i)) → (∀ i ∉ S, Eigen μ (U i) (y i)) → Good μ ρ U y by
    exact hh Finset.univ f hf (by simp)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro y _ hy
    exact good_actual hl hF hu he (fun i => hy i (by simp))
  | @insert i S _ ih =>
    intro y hy ha
    apply good_slot hl hu (fun j => (hy j).1) i (hy i)
    intro g hg
    apply ih
    · intro j
      by_cases h : j = i
      · rw [h,update_self]
        exact (Poly.atom hg).approx
      · rw [update_of_ne h]
        exact hy j
    · intro j hj
      by_cases h : j = i
      · rw [h,update_self]
        exact hg
      · rw [update_of_ne h]
        exact ha j (by simp [hj,h])

theorem pure_of_control (hl : ∀ n, Law (ρ n)) (hF : CancelsOn (eigenProduct μ U) ρ)
    (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹) : PureTests μ U ρ := by
  intro f hf hb
  have hu i := Pres.of_ergodic (he i) (hi i)
  exact (doubled_iff hl he hi (fun i => (hf i).1.1) hb).mpr
    ((good_actual_approx hl hF hu he hf).sq hl hu (fun i => (hf i).1))

end Dynamics.JointRotation
end
end

-- Source module Dynamics.AdvanceSquareProduct
section
/-! # A single countable set for all pure tests of a fixed system

The frequencies are chosen before the sequence of sampling laws.
The same set works for every bounded observable in the pure-point closure.
-/
open MeasureTheory
noncomputable section
namespace Dynamics.JointRotation

variable {X ι : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  [TopologicalSpace.SeparableSpace (Lp ℂ 2 μ)] {T : Equiv.Perm X}

theorem eigenSet_countable (ht : Pres μ T) : (eigenSet μ T).Countable :=
  (eigenvalues_countable ht).insert 1

variable [Fintype ι] {U : ι → Equiv.Perm X}

theorem eigenProduct_countable (hu : ∀ i, Pres μ (U i)) : (eigenProduct μ U).Countable :=
  Set.countable_pi (s := fun i => eigenSet μ (U i)) (fun i => eigenSet_countable (hu i))

theorem pure_countable_control (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹) :
    ∃ E : Set (ι → Circle), E.Countable ∧
      ∀ ρ : ℕ → Times ι → ℝ, (∀ n, Law (ρ n)) → CancelsOn E ρ → PureTests μ U ρ :=
  ⟨eigenProduct μ U,eigenProduct_countable (fun i => Pres.of_ergodic (he i) (hi i)),
    fun _ hl hc => pure_of_control hl hc he hi⟩

end Dynamics.JointRotation
end
end

-- Source module Dynamics.AdvanceWeightSelect
section
/-! # Diagonal large coefficients for a diffuse spectral law

A persistent integral forces infinitely many distinct frequencies. Choose a
fixed phase in one of four quadrants at each step, preserving a common
subsequence for every finite initial segment. -/
noncomputable section
open Filter Topology MeasureTheory Finset
open scoped Classical
namespace Dynamics.JointRotation.Offset

variable {Y : Type} [MeasurableSpace Y] {σ : Measure Y} [IsFiniteMeasure σ] [NoAtoms σ]

private theorem next_frequency {L : ℕ → Y → ℂ} (hL : ∀ n, Measurable (L n))
    (b : ∀ n y, ‖L n y‖ ≤ 1) {ε δ : ℝ} (hd : 0 < δ)
    (he : σ.real Set.univ * (2 * δ) < ε) {P : ℕ → Prop}
    (bad : ∃ᶠ n in atTop, P n) (large : ∀ n, P n → ε ≤ ∫ y, ‖L n y‖^2 ∂σ)
    (S : Finset Y) :
    ∃ y ∉ S, ∃ᶠ n in atTop, P n ∧ 2 * δ ≤ ‖L n y‖ := by
  by_contra h
  let F n y : ℝ := if P n then max (‖L n y‖^2 - 2 * δ) 0 else 0
  have hm (n : ℕ) : Measurable (F n) := by
    by_cases hn : P n
    · simp only [F, if_pos hn]
      exact (((hL n).norm.pow_const 2).sub measurable_const).max measurable_const
    · simp only [F, if_neg hn]; exact measurable_const
  have hb n y : ‖F n y‖ ≤ 1 := by
    by_cases hn : P n
    · rw [show F n y = _ from if_pos hn, Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le ((sub_le_self _ (by positivity)).trans (pow_le_one₀ (norm_nonneg _) (b n y)))
        zero_le_one
    simp [F, hn]
  have pointwise : ∀ᵐ y ∂σ, Tendsto (fun n => F n y) atTop (𝓝 0) := by
    have outside : ∀ᵐ y ∂σ, y ∉ S := by simpa [ae_iff] using S.measure_zero σ
    filter_upwards [outside] with y hy
    have he' := not_frequently.mp (show ¬ ∃ᶠ n in atTop, P n ∧ 2 * δ ≤ ‖L n y‖
      from fun hz => h ⟨y,hy,hz⟩)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [he'] with n hn
    by_cases hp : P n
    · have hlt : ‖L n y‖ < 2 * δ := lt_of_not_ge fun e => hn ⟨hp,e⟩
      have hs : ‖L n y‖^2 ≤ 2 * δ :=
        (sq_le (norm_nonneg _) (b n y)).trans hlt.le
      simp [F, hp, max_eq_right (sub_nonpos.mpr hs)]
    simp [F,hp]
  have lim := tendsto_integral_of_dominated_convergence (μ := σ) (F := F) (f := fun _ => 0)
    (fun _ => 1) (fun n => (hm n).aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ (hb n)) pointwise
  rw [integral_zero] at lim
  obtain ⟨n,hp,hn⟩ := (bad.and_eventually (lim.eventually (gt_mem_nhds (sub_pos.mpr he)))).exists
  have hint : Integrable (F n) σ :=
    (integrable_const 1).mono' (hm n).aestronglyMeasurable (ae_of_all _ (hb n))
  have est : (∫ y, ‖L n y‖^2 ∂σ) ≤ ∫ y, (F n y + 2 * δ) ∂σ := by
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
      (hint.add (integrable_const _)) (ae_of_all _ fun y => ?_)
    change ‖L n y‖^2 ≤ F n y + 2 * δ
    rw [show F n y = _ from if_pos hp]
    exact sub_le_iff_le_add.mp (le_max_left _ _)
  rw [integral_add hint (integrable_const _), integral_const, smul_eq_mul] at est
  linarith only [large n hp, hn, est]

private theorem quadrant {P : ℕ → Prop} {u : ℕ → ℂ} {δ : ℝ}
    (h : ∃ᶠ n in atTop, P n ∧ 2 * δ ≤ ‖u n‖) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∃ᶠ n in atTop, P n ∧ δ ≤ (z * u n).re := by
  have hf : ∃ᶠ n in atTop, (P n ∧ δ ≤ (u n).re) ∨ (P n ∧ δ ≤ -(u n).re) ∨
      (P n ∧ δ ≤ (u n).im) ∨ (P n ∧ δ ≤ -(u n).im) := by
    refine h.mono fun n hn => ?_
    by_contra! hq
    have h1 := abs_lt.mpr ⟨neg_lt.mp (hq.2.1 hn.1), hq.1 hn.1⟩
    have h2 := abs_lt.mpr ⟨neg_lt.mp (hq.2.2.2 hn.1), hq.2.2.1 hn.1⟩
    linarith only [h1, h2, hn.2, Complex.norm_le_abs_re_add_abs_im (u n)]
  simp only [frequently_or_distrib] at hf
  rcases hf with h | h | h | h
  · exact ⟨1, norm_one, by simpa using h⟩
  · exact ⟨-1, by simp, by simpa using h⟩
  · exact ⟨-Complex.I, by simp, by simpa using h⟩
  · exact ⟨Complex.I, by simp, by simpa using h⟩

/-- Failure of decay against a nonatomic finite measure forces arbitrarily
long lists of simultaneous, coherently oriented, large coefficients. -/
theorem select_frequencies {L : ℕ → Y → ℂ} (hL : ∀ n, Measurable (L n))
    (b : ∀ n y, ‖L n y‖ ≤ 1) {ε : ℝ} (he : 0 < ε)
    (bad : ∃ᶠ n in atTop, ε ≤ ∫ y, ‖L n y‖^2 ∂σ) :
    ∃ (δ : ℝ) (ξ : ℕ → Y) (z : ℕ → ℂ) (s : ℕ → ℕ), 0 < δ ∧ Function.Injective ξ ∧
      (∀ i, ‖z i‖ = 1) ∧ Tendsto s atTop atTop ∧
      ∀ n i, i < n → δ ≤ (z i * L (s n) (ξ i)).re := by
  obtain ⟨δ,hd,hδ⟩ := exists_pos_mul_lt he (σ.real Set.univ * 2)
  rw [mul_assoc] at hδ
  let keep (S : Finset (Y × ℂ)) (n : ℕ) :=
    ε ≤ (∫ y, ‖L n y‖^2 ∂σ) ∧ ∀ e ∈ S, δ ≤ (e.2 * L n e.1).re
  let State := {S : Finset (Y × ℂ) // ∃ᶠ n in atTop, keep S n}
  have expand (S : State) : ∃ e : Y × ℂ, e.1 ∉ S.val.image Prod.fst ∧ ‖e.2‖ = 1 ∧
      ∃ᶠ n in atTop, keep (insert e S.val) n := by
    obtain ⟨y,hy,hm⟩ := next_frequency hL b hd hδ S.property (fun _ hn => hn.1)
      (S.val.image Prod.fst)
    obtain ⟨c,hc,hf⟩ := quadrant hm
    refine ⟨(y,c),hy,hc,hf.mono fun n hn => ⟨hn.1.1, fun e he' => ?_⟩⟩
    rcases mem_insert.mp he' with rfl | hmem
    · exact hn.2
    · exact hn.1.2 e hmem
  choose next hnext using expand
  let step : State → State := fun S => ⟨insert (next S) S.val, (hnext S).2.2⟩
  let start : State := ⟨∅, bad.mono fun _ h => ⟨h, fun _ he' => by simp at he'⟩⟩
  let chain n := step^[n] start
  have eq (n : ℕ) : (chain (n+1)).val = insert (next (chain n)) (chain n).val := by
    unfold chain
    rw [Function.iterate_succ_apply']
  have mono : Monotone (fun n => (chain n).val) :=
    monotone_nat_of_le_succ fun n => by rw [eq]; exact subset_insert _ _
  let e n := next (chain n)
  have mem {i n : ℕ} (h : i < n) : e i ∈ (chain n).val := by
    apply mono (show i+1 ≤ n from h)
    change e i ∈ (chain (i+1)).val
    rw [eq]
    exact mem_insert_self _ _
  have ne {i j : ℕ} (h : i < j) : (e i).1 ≠ (e j).1 :=
    fun heq => (hnext (chain j)).1 (mem_image.mpr ⟨e i, mem h, heq⟩)
  choose s hs using fun j => ((chain j).property.and_eventually (eventually_ge_atTop j)).exists
  refine ⟨δ,fun n => (e n).1,fun n => (e n).2,s,hd,?_,fun n => (hnext (chain n)).2.1,
    tendsto_atTop_mono (fun j => (hs j).2) tendsto_id,fun n i hi => (hs n).1.2 _ (mem hi)⟩
  intro i j h
  exact le_antisymm (le_of_not_gt fun h' => ne h' h.symm) (le_of_not_gt fun h' => ne h' h)

end Dynamics.JointRotation.Offset
end
end

-- Source module Dynamics.AdvanceWeightMoment
section
/-! A positive linear lower bound for the first moments of a row of length N
contradicts its Haar second moment N under every absolutely continuous law. -/
noncomputable section
open Filter Topology MeasureTheory
namespace Dynamics.JointRotation.Offset

variable {K : Type} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K]
    [BorelSpace K] {m : Measure K} [IsProbabilityMeasure m] {h : K → ℝ}

private theorem truncation_bound {M δ N : ℝ} (hd : 0 < δ)
    (hi : Integrable h m) (hm : ∫ x, h x ∂m = 1)
    (B : C(K, ℝ)) (b : ∀ x, B x ∈ Set.Icc (0 : ℝ) N)
    (hsq : (∫ x, (B x)^2 ∂m) = N) :
    δ * (∫ x, B x * h x ∂m) ≤
      (δ^2 / 4) * N + M^2 + δ * N * (1 - (∫ x, min (h x) M ∂m)) := by
  have hiB := test_integrable hi B
  have hi2 : Integrable (fun x => B x ^ 2) m :=
    (B.continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ht : Integrable (fun x => min (h x) M) m := hi.inf (integrable_const _)
  have he : Integrable (fun x => h x - min (h x) M) m := hi.sub ht
  have cmp : (∫ x, δ * (B x * h x) ∂m) ≤ ∫ x,
      (δ^2 / 4) * B x ^ 2 + M^2 + δ * N * (h x - min (h x) M) ∂m := by
    refine integral_mono (hiB.const_mul δ)
      (((hi2.const_mul (δ^2 / 4)).add (integrable_const (M^2))).add (he.const_mul (δ * N))) ?_
    intro x
    change δ * (B x * h x) ≤
      (δ^2 / 4) * B x ^ 2 + M^2 + δ * N * (h x - min (h x) M)
    have h1 := mul_le_mul_of_nonneg_left (min_le_right (h x) M) (mul_nonneg hd.le (b x).1)
    have h2 := mul_le_mul_of_nonneg_right (b x).2
      (mul_nonneg hd.le (sub_nonneg.mpr (min_le_left (h x) M)))
    linarith only [h1, h2, sq_nonneg (δ * B x / 2 - M)]
  erw [integral_const_mul, integral_add ((hi2.const_mul (δ^2/4)).add (integrable_const (M^2)))
    (he.const_mul (δ * N)), integral_add (hi2.const_mul _) (integrable_const _),
    integral_const_mul, integral_const, integral_const_mul, integral_sub hi ht, hm, hsq] at cmp
  simpa using cmp

theorem small_row (hi : Integrable h m) (hn : ∀ x, 0 ≤ h x) (hm : ∫ x, h x ∂m = 1)
    (B : ℕ → C(K, ℝ)) (hb : ∀ (N : ℕ) x, B N x ∈ Set.Icc (0 : ℝ) (N : ℝ))
    (hsq : ∀ N : ℕ, (∫ x, B N x ^ 2 ∂m) = (N : ℝ)) {δ : ℝ} (hd : 0 < δ) :
    ∃ N : ℕ, (∫ x, B N x * h x ∂m) < (N : ℝ) * δ := by
  obtain ⟨M,hM⟩ := ((tail hi hn hm).eventually
    (lt_mem_nhds (show 1 - δ/2 < 1 from sub_lt_self _ (half_pos hd)))).exists
  obtain ⟨N,hN⟩ := exists_nat_gt ((M : ℝ)^2 / (δ^2/4))
  have hN' := (div_lt_iff₀ (by positivity : 0 < δ^2/4)).mp hN
  have hM' := mul_le_mul_of_nonneg_left
    (show 1 - (∫ x, min (h x) (M : ℝ) ∂m) ≤ δ/2 by linarith only [hM])
    (mul_nonneg hd.le (Nat.cast_nonneg N))
  refine ⟨N, lt_of_mul_lt_mul_left ?_ hd.le⟩
  linarith only [hN', hM', truncation_bound (M := (M : ℝ)) hd hi hm (B N) (hb N) (hsq N)]

end Dynamics.JointRotation.Offset
end
end

-- Source module Dynamics.AdvanceWeightSpectrum
section
/-! # Uniform decay on continuous spectrum under countable absolute continuity

A positive lower bound forces a fixed infinite sequence of distinct frequencies
and phases with simultaneous lower bounds on every finite prefix. Test the
absolute value of the corresponding finite character sum on one compact
image. Its Haar second moment is exactly the prefix length. Truncating the
limiting density contradicts linear growth of the first moment. -/
noncomputable section
open Filter Topology MeasureTheory Finset
open scoped Classical
namespace Dynamics.JointRotation.Offset

variable {ι : Type} [Fintype ι] {q : Times ι → ℝ} {ρ : ℕ → Times ι → ℝ}
    {w : Times ι → ℂ}

def weightedFourier (q : Times ι → ℝ) (w : Times ι → ℂ) (θ : ι → Circle) : ℂ :=
  expect q (fun x => w x * phase θ x)

private theorem bound (hw : ∀ x, ‖w x‖ ≤ 1) (θ : ι → Circle) (x : Times ι) :
    ‖w x * phase θ x‖ ≤ 1 := by rw [norm_mul, phase_norm, mul_one]; exact hw x

theorem weightedFourier_norm (hq : Law q) (hw : ∀ x, ‖w x‖ ≤ 1) (θ : ι → Circle) :
    ‖weightedFourier q w θ‖ ≤ 1 :=
  (bounded_sum (q := q) hq (bound hw θ)).2

theorem weightedFourier_continuous (hq : Law q) (hw : ∀ x, ‖w x‖ ≤ 1) :
    Continuous (weightedFourier q w) := by
  have hc x : Continuous (fun θ : ι → Circle => phase θ x) := by
    apply continuous_finset_prod
    intro i _
    have hh : Continuous (fun θ : ι → Circle => ((θ i ^ x i : Circle) : ℂ)) :=
      continuous_subtype_val.comp ((continuous_apply i).zpow _)
    simp_rw [coe_pow] at hh
    exact hh
  refine continuous_tsum (f := fun x (θ : ι → Circle) => (q x : ℂ) * (w x * phase θ x))
    (fun x => continuous_const.mul (continuous_const.mul (hc x))) hq.2.summable ?_
  intro x θ
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hq.1 x)]
  exact mul_le_of_le_one_right (hq.1 x) (bound hw θ x)

private def rowAbs (ξ : ℕ → ι → Circle) (z : ℕ → ℂ) (N : ℕ) :
    C((freqTest ξ).space, ℝ) :=
  ⟨fun x => ‖waveRow ξ z N x‖, (waveRow ξ z N).continuous.norm⟩

private theorem row_lower (hq : Law q) (hw : ∀ x, ‖w x‖ ≤ 1)
    {ξ : ℕ → ι → Circle} {z : ℕ → ℂ} {δ : ℝ} {N : ℕ}
    (lower : ∀ i < N, δ ≤ (z i * weightedFourier q w (ξ i)).re) :
    (N : ℝ) * δ ≤ sample (freqTest ξ).observe q (rowAbs ξ z N) := by
  let P x := waveRow ξ z N ((freqTest ξ).observe x)
  have eq : (∑ i ∈ range N, z i * weightedFourier q w (ξ i)) =
      expect q (fun x => w x * P x) := by
    have si i := ((bounded_sum (q := q) hq (bound hw (ξ i))).1.of_norm.hasSum).mul_left (z i)
    have hs := (hasSum_sum (s := range N) fun i _ => si i).tsum_eq
    unfold weightedFourier expect
    rw [← hs]
    apply tsum_congr
    intro x
    have hP : P x = ∑ i ∈ range N, z i * phase (ξ i) x := by
      simp only [P, waveRow, ContinuousMap.coe_mk, coord_phase]
    dsimp only
    rw [hP, mul_sum, mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  have lo : (N : ℝ) * δ ≤ (∑ i ∈ range N, z i * weightedFourier q w (ξ i)).re := by
    rw [Complex.re_sum]
    simpa only [sum_const, card_range, nsmul_eq_mul] using
      (sum_le_sum (s := range N) fun i hi => lower i (mem_range.mp hi))
  rw [eq] at lo
  refine (lo.trans (Complex.re_le_norm _)).trans ?_
  have hle (x) : ‖(q x : ℂ) * (w x * P x)‖ ≤ clip (freqTest ξ).observe q (rowAbs ξ z N) x := by
    change _ ≤ q x * ‖P x‖
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hq.1 _), norm_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (hw _)) (hq.1 _)
  have sm := clip_sum (freqTest ξ).observe (p := q) hq (rowAbs ξ z N)
  have st := (Summable.of_norm_bounded _ sm hle).norm
  exact (norm_tsum_le_tsum_norm st).trans (st.tsum_le_tsum hle sm)

theorem CountableAC.no_large_prefix (ac : CountableAC ρ) (hp : ∀ n, Law (ρ n))
    {ξ : ℕ → ι → Circle} (hi : Function.Injective ξ)
    {z : ℕ → ℂ} (hz : ∀ i, ‖z i‖ = 1)
    {s : ℕ → ℕ} (hs : Tendsto s atTop atTop)
    {w : ℕ → Times ι → ℂ} (hw : ∀ n x, ‖w n x‖ ≤ 1)
    {δ : ℝ} (hd : 0 < δ)
    (lower : ∀ n i, i < n → δ ≤ (z i * weightedFourier (ρ (s n)) (w (s n)) (ξ i)).re) :
    False := by
  obtain ⟨t,h,ht,hint,hn,hm,hl⟩ := (ac (frequencyMap ξ)).subseq (fun n => hp n) s hs
  obtain ⟨N,hsmall⟩ := small_row hint hn hm (rowAbs ξ z)
    (fun N x => ⟨norm_nonneg (waveRow ξ z N x), row_bound hz N x⟩) (row_second hi hz) hd
  apply not_lt_of_ge _ hsmall
  refine ge_of_tendsto (hl (rowAbs ξ z N)) ?_
  filter_upwards [ht.eventually (eventually_ge_atTop N)] with j hj
  exact row_lower (hp _) (hw _) fun i hi' => lower _ i (hi'.trans_le hj)

/-- Continuous-spectrum lemma, uniform in all scalar weights of modulus at
most one. On a discrete law every dominated complex measure has this form. -/
theorem continuous_spectrum [MeasurableSpace (ι → Circle)] [BorelSpace (ι → Circle)]
    (hp : ∀ n, Law (ρ n)) (ac : CountableAC ρ)
    (σ : Measure (ι → Circle)) [IsFiniteMeasure σ] [NoAtoms σ]
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ w : Times ι → ℂ, (∀ x, ‖w x‖ ≤ 1) →
      (∫ θ, ‖weightedFourier (ρ n) w θ‖^2 ∂σ) < ε := by
  let bad (n : ℕ) := ∃ w : Times ι → ℂ, (∀ x, ‖w x‖ ≤ 1) ∧
    ε ≤ ∫ θ, ‖weightedFourier (ρ n) w θ‖^2 ∂σ
  suffices h : ¬ ∃ᶠ n in atTop, bad n by
    filter_upwards [not_frequently.mp h] with n hn w hw
    exact lt_of_not_ge fun h' => hn ⟨w,hw,h'⟩
  intro hf
  have choose_w n : ∃ w : Times ι → ℂ, (∀ x, ‖w x‖ ≤ 1) ∧
      (bad n → ε ≤ ∫ θ, ‖weightedFourier (ρ n) w θ‖^2 ∂σ) := by
    by_cases h : bad n
    · obtain ⟨w,hw,hw'⟩ := h
      exact ⟨w,hw,fun _ => hw'⟩
    exact ⟨fun _ => 0,fun _ => by simp,fun h' => False.elim (h h')⟩
  choose w hw large using choose_w
  obtain ⟨δ,ξ,z,s,hd,hi,hz,hs,lower⟩ := select_frequencies
    (L := fun n => weightedFourier (ρ n) (w n))
    (fun n => (weightedFourier_continuous (hp n) (hw n)).measurable)
    (fun n => weightedFourier_norm (hp n) (hw n)) he (hf.mono large)
  exact ac.no_large_prefix hp hi hz hs hw hd lower

/-- Pointwise division gives a bounded scalar weight for every dominated
complex lattice measure, including points of zero sampling probability. -/
theorem dominated_weight {A : Type} {q : A → ℝ} {l : A → ℂ} (hq : ∀ x, 0 ≤ q x)
    (hl : ∀ x, ‖l x‖ ≤ q x) : ∃ w : A → ℂ, (∀ x, ‖w x‖ ≤ 1) ∧
      ∀ x, (q x : ℂ) * w x = l x := by
  have hz x (h : q x = 0) : l x = 0 := norm_le_zero_iff.mp ((hl x).trans_eq h)
  refine ⟨fun x => l x / (q x : ℂ), ?_, ?_⟩
  · intro x
    rcases (hq x).eq_or_lt with h | h
    · simp [hz x h.symm]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg h.le, div_le_one h]
    exact hl x
  · intro x
    rcases (hq x).eq_or_lt with h | h
    · simp [hz x h.symm]
    exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr h.ne')

/-- The exact dominated-measure form of the continuous-spectrum estimate. -/
theorem continuous_spectrum_dominated [MeasurableSpace (ι → Circle)] [BorelSpace (ι → Circle)]
    (hp : ∀ n, Law (ρ n)) (ac : CountableAC ρ)
    (σ : Measure (ι → Circle)) [IsFiniteMeasure σ] [NoAtoms σ]
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ l : Times ι → ℂ, (∀ x, ‖l x‖ ≤ ρ n x) →
      (∫ θ, ‖∑' x, l x * phase θ x‖^2 ∂σ) < ε := by
  filter_upwards [continuous_spectrum hp ac σ ε he] with n hn l hl
  obtain ⟨w, hw, eq⟩ := dominated_weight (hp n).1 hl
  simpa only [weightedFourier, expect, ← mul_assoc, eq] using hn w hw

end Dynamics.JointRotation.Offset
end
end

-- Source module Dynamics.AdvanceWeightAtoms
section
/-! # Countably many cancellation tests for an arbitrary finite spectral measure

The point masses supply the countable list. Outside the list, absolute
continuity on countable tori already guarantees decay in the mean. -/
noncomputable section
open Filter Topology MeasureTheory
namespace Dynamics.JointRotation.Offset

variable {ι : Type} [Fintype ι] [MeasurableSpace (ι → Circle)] [BorelSpace (ι → Circle)]

private theorem firstMoment (σ : Measure (ι → Circle)) [IsFiniteMeasure σ]
    (f : (ι → Circle) → ℝ) (hc : Continuous f) (δ : ℝ) :
    δ * (∫ θ, f θ ∂σ) ≤ (∫ θ, (f θ)^2 ∂σ) + σ.real Set.univ * δ^2 := by
  have hi := hc.integrable_of_hasCompactSupport (μ := σ) (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun θ => (f θ)^2) σ :=
    (hc.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h : (∫ θ, δ * f θ ∂σ) ≤ (∫ θ, (f θ)^2 + δ^2 ∂σ) := by
    refine integral_mono (hi.const_mul δ) (hj.add (integrable_const _)) ?_
    intro θ
    change δ * f θ ≤ (f θ)^2 + δ^2
    nlinarith [sq_nonneg (f θ - δ)]
  rwa [integral_const_mul, integral_add hj (integrable_const _), integral_const,
    smul_eq_mul] at h

omit [MeasurableSpace (ι → Circle)] [BorelSpace (ι → Circle)] in
theorem fourier_continuous {q : Times ι → ℝ} (hq : Law q) : Continuous (fourier q) := by
  have e : fourier q = weightedFourier q (fun _ => 1) := by
    funext θ
    simp only [weightedFourier, expect, one_mul, fourier, phase]
  rw [e]
  exact weightedFourier_continuous (q := q) (w := fun _ => 1) hq (fun x => by simp)

theorem diffuse_fourier (σ : Measure (ι → Circle)) [IsFiniteMeasure σ] [NoAtoms σ]
    {r : ℕ → Times ι → ℝ} (hp : ∀ n, Law (r n)) (ac : CountableAC r) :
    Tendsto (fun n => ∫ θ, ‖fourier (r n) θ‖ ∂σ) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  let δ := ε / (σ.real Set.univ + 1)
  have hp' : 0 < σ.real Set.univ + 1 := by positivity
  have hd : 0 < δ := div_pos he hp'
  have eq : δ * (σ.real Set.univ + 1) = ε := div_mul_cancel₀ ε hp'.ne'
  filter_upwards [continuous_spectrum hp ac σ _ (sq_pos_of_pos hd)] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  have h : (∫ θ, ‖fourier (r n) θ‖^2 ∂σ) < δ^2 := by
    simpa only [weightedFourier, expect, one_mul, fourier, phase] using
      hn (fun _ => 1) (fun x => by simp)
  apply lt_of_mul_lt_mul_left _ hd.le
  refine lt_of_le_of_lt (firstMoment σ _ (fourier_continuous (hp n)).norm δ) ?_
  linarith only [h, congrArg (δ * ·) eq]

theorem countable_fourier (ν : Measure (ι → Circle)) [IsFiniteMeasure ν] (hz : ν {1} = 0) :
    ∃ E : Set (ι → Circle), E.Countable ∧
      ∀ r : ℕ → Times ι → ℝ, (∀ n, Law (r n)) → CountableAC r → CancelsOn E r →
        Tendsto (fun n => ∫ θ, ‖fourier (r n) θ‖ ∂ν) atTop (𝓝 0) := by
  let E := {θ : ι → Circle | 0 < ν {θ}}
  have hc : E.Countable := Measure.countable_meas_level_set_pos (μ := ν) measurable_id
  have hm : MeasurableSet E := hc.measurableSet
  haveI : NoAtoms (ν.restrict Eᶜ) := by
    constructor
    intro θ
    rw [Measure.restrict_apply (measurableSet_singleton _)]
    by_cases hθ : θ ∈ E
    · have he : {θ} ∩ Eᶜ = (∅ : Set (ι → Circle)) := by
        ext x
        constructor
        · rintro ⟨hx,hn⟩
          rw [Set.mem_singleton_iff] at hx
          subst x
          exact False.elim (hn hθ)
        · exact fun h => False.elim h
      rw [he, measure_empty]
    exact measure_mono_null Set.inter_subset_left (nonpos_iff_eq_zero.mp (le_of_not_gt hθ))
  refine ⟨E, hc, fun r hp ac hE => ?_⟩
  have ht : ∀ᵐ θ ∂(ν.restrict E), Tendsto (fun n => ‖fourier (r n) θ‖) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_mem hm] with θ hθ
    have hne : θ ≠ 1 := by
      rintro rfl
      exact (show 0 < ν {1} from hθ).ne' hz
    simpa only [norm_zero] using (hE θ hθ hne).norm
  have b n θ : ‖‖fourier (r n) θ‖‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    simpa only [weightedFourier, expect, one_mul, fourier, phase] using
      weightedFourier_norm (q := r n) (w := fun _ => 1) (hp n) (fun x => by simp) θ
  have ha := tendsto_integral_of_dominated_convergence (μ := ν.restrict E)
    (F := fun n θ => ‖fourier (r n) θ‖) (f := fun _ => (0 : ℝ)) (fun _ => 1)
    (fun n => (fourier_continuous (hp n)).norm.aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ (b n)) ht
  rw [integral_zero] at ha
  have hs := ha.add (diffuse_fourier (ν.restrict Eᶜ) hp ac)
  rw [zero_add] at hs
  refine hs.congr fun n => integral_add_compl hm ?_
  exact (fourier_continuous (hp n)).norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end Dynamics.JointRotation.Offset
end
end

-- Source module Dynamics.AdvancePairControl
section
/-! An individual doubled spectral test requires only countably many
frequencies under absolute continuity. Collapse each nontrivial frequency
pair to a nontrivial component before using the diffuse estimate. -/
open Filter Topology MeasureTheory
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation
open Offset
local instance measControl : MeasurableSpace Circle := borel Circle
local instance borelControl : BorelSpace Circle := ⟨rfl⟩
set_option synthInstance.maxSize 2048
variable {ι : Type} [Fintype ι]

def chooseSide (p : Spectrum ι) : ι → Circle := if p.1 = 1 then p.2 else p.1

theorem chooseSide_meas : Measurable (chooseSide (ι := ι)) :=
  Measurable.ite (show MeasurableSet {p : Spectrum ι | p.1 = 1} from
    measurable_fst (measurableSet_singleton (1 : ι → Circle))) measurable_snd measurable_fst

theorem chooseSide_le {q : Times ι → ℝ} (h : Law q) (θ : Spectrum ι) :
    ‖expect (twice q) (paired θ)‖ ≤ ‖fourier q (chooseSide θ)‖ := by
  have hp : expect (twice q) (paired θ) = fourier q θ.1 * fourier q θ.2 :=
    product_expect (q := q) h (f := phase θ.1) (g := phase θ.2)
      (fun a => (phase_norm _ a).le) (fun a => (phase_norm _ a).le)
  rw [hp,chooseSide]
  split
  · rename_i hz
    rw [hz,fourier_one h,one_mul]
  · rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (bounded_sum (q := q) h (f := phase θ.2) (fun a => (phase_norm _ a).le)).2

def TestControl (f : PairTimes ι → ℂ) : Prop :=
  ∃ E : Set (ι → Circle), E.Countable ∧
    ∀ r : ℕ → Times ι → ℝ, (∀ n, Law (r n)) → CountableAC r → CancelsOn E r →
      Tendsto (fun n => expect (twice (r n)) f) atTop (𝓝 0)

theorem transform_control (μ : Measure (Spectrum ι)) [IsFiniteMeasure μ]
    (hz : μ {1} = 0) : TestControl (transform μ) := by
  have he : μ.map chooseSide {1} = 0 := by
    rw [Measure.map_apply (chooseSide_meas (ι := ι)) (measurableSet_singleton (1 : ι → Circle))]
    apply measure_mono_null _ hz
    rintro ⟨a,b⟩ h
    change (if a = 1 then b else a) = 1 at h
    split at h
    · exact Prod.ext (by assumption) h
    · contradiction
  obtain ⟨E,hE,lim⟩ := countable_fourier _ he
  refine ⟨E,hE, fun r hr ac hc => tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
  refine squeeze_zero (fun n => norm_nonneg _) ?_ (lim r hr ac hc)
  intro n
  have ct := fourier_continuous (hr n)
  rw [integral_map chooseSide_meas.aemeasurable ct.norm.aestronglyMeasurable]
  have sw := exchange (μ := μ) (double_prob (q := r n) (hr n)) (fun m θ => paired θ m)
    (fun m => (paired_cont m).measurable) (fun m θ => (paired_bound θ m).le)
  unfold transform
  rw [sw]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
    (ae_of_all _ fun _ => norm_nonneg _) ?_ (ae_of_all _ (chooseSide_le (hr n))))
  apply (integrable_const (1:ℝ)).mono' (ct.norm.measurable.comp chooseSide_meas).aestronglyMeasurable
  refine ae_of_all _ fun p => ?_
  rw [Function.comp_apply,Real.norm_of_nonneg (norm_nonneg _)]
  exact (bounded_sum (q := r n) (hr n) (f := phase (chooseSide p))
    (fun a => (phase_norm _ a).le)).2

theorem Spectral.control {f : PairTimes ι → ℂ} (hf : Spectral f) :
    (∃ C : ℝ, ∀ p, ‖f p‖ ≤ C) ∧ TestControl f := by
  induction hf with
  | basic μ hμ =>
    refine ⟨⟨1 * μ.real Set.univ,fun p => norm_integral_le_of_norm_le_const ?_⟩,
      transform_control μ hμ⟩
    exact ae_of_all _ fun θ => (paired_bound θ p).le
  | @add f g _ _ ih ik =>
    obtain ⟨⟨C,hf⟩,S,hS,t⟩ := ih
    obtain ⟨⟨D,hg⟩,T,hT,u⟩ := ik
    refine ⟨⟨C+D,fun p => (norm_add_le _ _).trans (add_le_add (hf p) (hg p))⟩,
      S ∪ T,hS.union hT,fun r h ac hc => ?_⟩
    have hh := (t r h ac (hc.restrict Set.subset_union_left)).add
      (u r h ac (hc.restrict Set.subset_union_right))
    rw [zero_add] at hh
    refine hh.congr fun n => ?_
    have q := double_prob (q := r n) (h n)
    simp only [expect,mul_add,(bounded_sum q hf).1.of_norm.tsum_add (bounded_sum q hg).1.of_norm]
  | @scale c f _ ih =>
    obtain ⟨⟨C,hf⟩,S,hS,t⟩ := ih
    refine ⟨⟨‖c‖ * C, fun p => (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left (hf p) (norm_nonneg _))⟩,S,hS,fun r h ac hc => ?_⟩
    have hh := (t r h ac hc).const_mul c
    rw [mul_zero] at hh
    refine hh.congr fun n => ?_
    change c * expect _ _ = _
    rw [expect,←tsum_mul_left]
    apply tsum_congr
    intro m
    ring
end Dynamics.JointRotation
end
end

-- Source module Dynamics.AdvanceEventControl
section
/-! A countable family suffices for each entire event, including every
threshold at which its probability might fail to go to zero. -/
open Filter MeasureTheory Topology
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation
variable {ι : Type} [Fintype ι] {S : Set (PairTimes ι)}

theorem SmallEvent.control_at (hs : SmallEvent S) (δ : ℝ) (hδ : 0 < δ) :
    ∃ E : Set (ι → Circle), E.Countable ∧
      ∀ ρ : ℕ → Times ι → ℝ, (∀ n, Law (ρ n)) → CancelsOn E ρ →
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
  obtain ⟨E,hE,control⟩ := control_haar (μ := μ) hd sep g
  refine ⟨E,hE,fun ρ h hc => ?_⟩
  have hv := (Complex.continuous_re.tendsto _).comp (control ρ h hc)
  have hl : (∫ x, g x ∂μ).re < δ := by
    have heq : (∫ x, g x ∂μ) = ((∫ x, f x ∂μ : ℝ) : ℂ) :=
      integral_ofReal (𝕜 := ℂ) (f := ⇑f) (μ := μ)
    rw [heq,Complex.ofReal_re]
    exact le.trans_lt ltv
  filter_upwards [hv.eventually (gt_mem_nhds hl)] with n hn
  exact lt_of_le_of_lt (event_majorant (double_prob (q := ρ n) (h n)) S
    (fun m => f (walk a b m)) (fun m => hb _) (fun m hm => h1 (he m hm))) hn

theorem SmallEvent.control (hs : SmallEvent S) :
    ∃ E : Set (ι → Circle), E.Countable ∧
      ∀ ρ : ℕ → Times ι → ℝ, (∀ n, Law (ρ n)) → CancelsOn E ρ →
        Tendsto (fun n => mass (twice (ρ n)) S) atTop (𝓝 0) := by
  choose E hE c using fun j : ℕ => hs.control_at (1/((j:ℝ)+1)) (by positivity)
  refine ⟨⋃ j, E j,Set.countable_iUnion hE,fun r h hc => Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  obtain ⟨j,hj⟩ := exists_nat_one_div_lt hε
  filter_upwards [c j r h (hc.restrict (Set.subset_iUnion E j))] with n hn
  have hz : 0 ≤ mass (twice (r n)) S := by
    apply tsum_nonneg
    intro x
    apply mul_nonneg ((double_prob (q := r n) (h n)).1 x)
    by_cases h : x ∈ S <;> simp [Set.indicator,h]
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hz]
  exact hn.trans hj

end Dynamics.JointRotation
end
end

-- Source module Dynamics.AdvanceKernelTransfer
section
/-! Transfer of decay for any nonnegative bounded two-sample statistic
from a flat model to absolutely continuous subsequential limits. -/
noncomputable section
open MeasureTheory Filter Topology Dynamics.Joint.Strip
namespace Dynamics.JointRotation.Offset
variable {A : Type}
variable {K : Type} [TopologicalSpace K] [T2Space K] [CompactSpace K]
    [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
    {m : Measure K} [IsProbabilityMeasure m] [m.WeaklyRegular]
    {π : A → K} {ρ υ : ℕ → A → ℝ} {h : K → ℝ}
    {k : A × A → ℝ}

theorem kernel_of_density (hp : ∀ n, prob (ρ n)) (hu : ∀ n, prob (υ n))
    (hd : Density π ρ m h) (hl : Flat π υ m) (hi : Integrable h m)
    (hn : ∀ x, 0 ≤ h x) (hm : ∫ x, h x ∂m = 1) (hk : ∀ x, k x ∈ Set.Icc (0 : ℝ) 1)
    (flat : ∀ (s : ℕ → ℕ) (r : ℕ → A → ℝ), Tendsto s atTop atTop →
      (∀ j, prob (r j)) → Flat π r m →
      (∀ᶠ j in atTop, ∀ x, r j x ≤ 2 * (ρ (s j) x + υ (s j) x)) →
      Tendsto (fun j => mean (twice (r j)) k) atTop (𝓝 0)) :
    Tendsto (fun n => mean (twice (ρ n)) k) atTop (𝓝 0) := by
  apply not_positive _ (fun n => (weighted (double_prob (hp n)) hk).2.1)
  rintro ⟨δ, hδ, bad⟩
  have tailLim : Tendsto (fun j : ℕ => 1 - (∫ x, min (h x) (j : ℝ) ∂m)^2)
      atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ((tail hi hn hm).pow 2)
  obtain ⟨N, hN, hsmall⟩ := ((eventually_ge_atTop (1 : ℕ)).and
    (tailLim.eventually (gt_mem_nhds hδ))).exists
  have hM : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  obtain ⟨s, r, v, c, hs, hbad, hr, hflat, hdom, hc, hct, hv, hle, ht⟩ :=
    complete hp hu hd hl hi hn hM bad
  have lim := ((hct.pow 2).mul (flat s r hs hr hflat hdom)).add
    ((tendsto_const_nhds (x := (1 : ℝ))).sub (ht.pow 2))
  simp only [mul_zero, zero_add] at lim
  have le := ge_of_tendsto' lim (fun j => (hbad j).trans
    (doubled_bound (hp (s j)) (hr j) (hc j).le (hv j) (hle j) hk))
  exact (not_lt_of_ge le) hsmall

theorem kernel_of_flat (hp : ∀ n, prob (ρ n)) (hu : ∀ n, prob (υ n))
    (hd : SubseqAC π ρ m) (hl : Flat π υ m) (hk : ∀ x, k x ∈ Set.Icc (0 : ℝ) 1)
    (flat : ∀ r : ℕ → A → ℝ, (∀ j, prob (r j)) → Flat π r m →
      Tendsto (fun j => mean (twice (r j)) k) atTop (𝓝 0)) :
    Tendsto (fun n => mean (twice (ρ n)) k) atTop (𝓝 0) := by
  apply not_positive _ (fun n => (weighted (double_prob (hp n)) hk).2.1)
  rintro ⟨δ,hδ,bad⟩
  choose s hs using fun j => (bad.and_eventually (eventually_ge_atTop j)).exists
  have sl : Tendsto s atTop atTop := tendsto_atTop_mono (fun j => (hs j).2) tendsto_id
  obtain ⟨t,h,tl,hi,hn,hm,hd'⟩ := hd s sl
  have suv : Flat π (fun j => υ (s (t j))) m := fun f => (hl f).comp (sl.comp tl)
  have lim := kernel_of_density (fun j => hp (s (t j))) (fun j => hu (s (t j)))
    hd' suv hi hn hm hk (fun _ r _ hr hflat _ => flat r hr hflat)
  exact (not_lt_of_ge (ge_of_tendsto' lim (fun j => (hs (t j)).1))) hδ

end Dynamics.JointRotation.Offset
end
end

-- Source module Dynamics.AdvanceWeightFlat
section
/-! Each nontrivial listed frequency cancels once the single compact
observation carrying the list has its prescribed Haar limit. -/
noncomputable section
open MeasureTheory Filter Topology
namespace Dynamics.JointRotation.Offset

theorem Flat.complex_limit {A K : Type} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] {m : Measure K} [IsProbabilityMeasure m]
    {π : A → K} {ρ : ℕ → A → ℝ} (h : Flat π ρ m)
    (hp : ∀ n, prob (ρ n)) (g : C(K, ℂ)) :
    Tendsto (fun n => expect (ρ n) (fun x => g (π x))) atTop (𝓝 (∫ x, g x ∂m)) := by
  have hi : Integrable g m :=
    g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let vr : C(K, ℝ) := ⟨fun x => (g x).re, Complex.continuous_re.comp g.continuous⟩
  let vi : C(K, ℝ) := ⟨fun x => (g x).im, Complex.continuous_im.comp g.continuous⟩
  have sm n := (bounded_sum (hp n) (f := fun x => g (π x))
    (fun _ => g.norm_coe_le_norm _)).1.of_norm
  have hr := h vr
  have hj := h vi
  have er n : sample π (ρ n) vr = (expect (ρ n) fun x => g (π x)).re := by
    rw [expect, Complex.re_tsum (sm n)]
    simp [sample,vr]
  have ei n : sample π (ρ n) vi = (expect (ρ n) fun x => g (π x)).im := by
    rw [expect, Complex.im_tsum (sm n)]
    simp [sample,vi]
  simp_rw [er] at hr
  simp_rw [ei] at hj
  have ir : (∫ x, (g x).re ∂m) = (∫ x, g x ∂m).re := integral_re hi
  have ii : (∫ x, (g x).im ∂m) = (∫ x, g x ∂m).im := integral_im hi
  simp only [vr,ContinuousMap.coe_mk,ir] at hr
  simp only [vi,ContinuousMap.coe_mk,ii] at hj
  have hc := (Complex.continuous_ofReal.continuousAt.tendsto.comp hr).add
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp hj).mul_const Complex.I)
  simpa only [Function.comp_def, Complex.re_add_im] using hc

variable {ι : Type} [Fintype ι] {ρ : ℕ → Times ι → ℝ} {ξ : ℕ → ι → Circle}

theorem freq_limit (hp : ∀ n, Law (ρ n))
    (hf : Flat (freqTest ξ).observe ρ (freqTest ξ).law) (j : ℕ) :
    Tendsto (fun n => fourier (ρ n) (ξ j)) atTop
      (𝓝 (∫ x, coord ξ j x ∂(freqTest ξ).law)) := by
  have h := hf.complex_limit (fun n => hp n) (coord ξ j)
  simp_rw [coord_phase] at h
  exact h

theorem freq_cancel (hp : ∀ n, Law (ρ n))
    (hf : Flat (freqTest ξ).observe ρ (freqTest ξ).law) (j : ℕ) (hne : ξ j ≠ 1) :
    Tendsto (fun n => fourier (ρ n) (ξ j)) atTop (𝓝 0) := by
  have flat : Flat (freqTest ξ).observe (box ι) (freqTest ξ).law :=
    (torusRotation (frequencyMap ξ)).flat (box_law ι) (box_cancel ι)
  have e := tendsto_nhds_unique (freq_limit (box_law ι) flat j) (box_cancel ι _ hne)
  rw [← e]
  exact freq_limit hp hf j

end Dynamics.JointRotation.Offset
end
end

-- Source module Dynamics.AdvanceACExclusion
section
/-! The exceptional event bound is valid under the full countable torus
absolute continuity hypothesis, including laws with persistent Fourier biases. -/
open Filter MeasureTheory Topology
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation
open Dynamics.Joint.Strip Offset
variable {ι : Type} [Fintype ι] {ρ : ℕ → Times ι → ℝ}

theorem countable_flat (E : Set (ι → Circle)) (hE : E.Countable) :
    ∃ ψ : TorusHom ι, ∀ r : ℕ → Times ι → ℝ, (∀ n, Law (r n)) →
      Flat (torusTest ψ).observe r (torusTest ψ).law → CancelsOn E r := by
  obtain ⟨ξ,hξ⟩ := Set.countable_iff_exists_subset_range.mp hE
  refine ⟨frequencyMap ξ, fun r hr hf z hz hn => ?_⟩
  obtain ⟨j,rfl⟩ := hξ hz
  exact freq_cancel hr hf j hn

theorem small_event_ac (hl : ∀ n, Law (ρ n)) (ac : CountableAC ρ)
    {S : Set (PairTimes ι)} (hs : SmallEvent S) :
    Tendsto (fun n => mass (twice (ρ n)) S) atTop (𝓝 0) := by
  obtain ⟨E,hE,control⟩ := hs.control
  obtain ⟨ψ,hψ⟩ := countable_flat E hE
  have hk (x) : S.indicator (fun _ => (1:ℝ)) x ∈ Set.Icc (0:ℝ) 1 := by
    by_cases hx : x ∈ S <;> simp [hx]
  exact kernel_of_flat (fun n => hl n) (box_law ι) ((ac ψ).subseq (fun n => hl n))
    ((torusRotation ψ).flat (box_law ι) (box_cancel ι)) hk
    (fun r hr hf => control r hr (hψ r hr hf))

theorem excludes_transport_ac (hl : ∀ n, Law (ρ n)) (ac : CountableAC ρ) :
    ¬ LocalWitness ρ := by
  rintro ⟨J,jt,e,Z,A,atp,mz,ν,nf,p,hb,hm,hg,hp⟩
  have law n := double_prob (q := ρ n) (hl n)
  have bound a n z := (Joint.Strip.weighted (law n) (hb a z)).2
  obtain ⟨a,ha⟩ := fixed_choice (fun a n => ∫ z, mean (twice (ρ n)) (p a z) ∂ν)
    (fun a n => integral_nonneg (fun z => (bound a n z).1)) hp
  obtain ⟨z,hz,h⟩ := fixed_fiber (fun n z => mean (twice (ρ n)) (p a z))
    (hm a) (bound a) _ (hg a) ha
  have small := small_transported boxes (fun N g => grid_tests N g (powerLift N g)) hz
  obtain ⟨δ,hd,hfreq⟩ := h.mono (fun n => Joint.Strip.mass_mono (s := {x | 0 < p a z x})
    (law n) (hb a z) (fun _ h => h))
  exact hfreq (((small_event_ac hl ac small).eventually (gt_mem_nhds hd)).mono
    fun _ h => not_le.mpr h)

end Dynamics.JointRotation
end
end

-- Source module Dynamics.AdvanceSystemTests
section
/-! A single countable set controls all tests on a fixed separable
probability space. The set is chosen before the input functions and laws. -/
open MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation
open Offset
variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {U : ι → Equiv.Perm X}

theorem pair_countable_control [TopologicalSpace.SeparableSpace (Lp ℂ 1 μ)]
    (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (co : ∀ i j, Commute (U i) (U j)) :
    ∃ E : Set (ι → Circle), E.Countable ∧
      ∀ r : ℕ → Times ι → ℝ, (∀ n, Law (r n)) → CountableAC r →
        CancelsOn E r → PairTests μ U r := by
  obtain ⟨G,hG,dense⟩ := countable_pair_tests μ (U := U) (fun i => Pres.of_ergodic (he i) (hi i))
  have controls (p : {s : (ι ⊕ ι) × (ι ⊕ ι) // s.1 ≠ s.2}) (m n : ℕ) :=
    (pair_spectra μ U he hi co p.val.1 p.val.2 p.property (G m) (G n) (hG m) (hG n)).control.2
  unfold TestControl at controls
  choose S hS lim using controls
  refine ⟨⋃ p, ⋃ m, ⋃ n, S p m n, Set.countable_iUnion fun p =>
    Set.countable_iUnion fun m => Set.countable_iUnion (hS p m), ?_⟩
  intro r hr ac hc
  refine dense r hr ?_
  intro i j hij m n
  let p : {s : (ι ⊕ ι) × (ι ⊕ ι) // s.1 ≠ s.2} := ⟨(i,j),hij⟩
  exact lim p m n r hr ac (hc.restrict (fun _ hz =>
    Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨n,hz⟩⟩⟩))

theorem system_tests [TopologicalSpace.SeparableSpace (Lp ℂ 1 μ)]
    [TopologicalSpace.SeparableSpace (Lp ℂ 2 μ)]
    (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (co : ∀ i j, Commute (U i) (U j)) :
    ∃ ψ : TorusHom ι, ∀ r : ℕ → Times ι → ℝ, (∀ n, Law (r n)) → CountableAC r →
      Flat (torusTest ψ).observe r (torusTest ψ).law → PairTests μ U r ∧ PureTests μ U r := by
  obtain ⟨P,hP,pair⟩ := pair_countable_control he hi co
  obtain ⟨Q,hQ,pure⟩ := pure_countable_control he hi
  obtain ⟨ψ,hψ⟩ := countable_flat _ (hP.union hQ)
  refine ⟨ψ,fun r hr ac flat => ?_⟩
  have hc := hψ r hr flat
  exact ⟨pair r hr ac (hc.restrict Set.subset_union_left),
    pure r hr (hc.restrict Set.subset_union_right)⟩
end Dynamics.JointRotation
end
end

-- Source module Dynamics.AdvanceWeightOne
section
/-! # One unrestricted observable under (AC)

Push the atomless spectral measure of an arbitrary Kronecker-orthogonal
observable onto a coordinate axis. The exact squared error is the continuous
spectrum integral, for every dominated scalar weight. -/
noncomputable section
open Filter Topology MeasureTheory Finset
open scoped ComplexConjugate Classical
namespace Dynamics.JointRotation.Offset
open Diagonal
local instance oneCircleMeas : MeasurableSpace Circle := borel Circle
local instance oneCircleBorel : BorelSpace Circle := ⟨rfl⟩

variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T : Equiv.Perm X} {g : X → ℂ} {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}

private def axis (i : ι) (z : Circle) (j : ι) := if j = i then z else 1

omit [Fintype ι] in
private theorem axis_cont (i : ι) : Continuous (axis i) := by
  apply continuous_pi
  intro j
  by_cases h : j = i
  · simpa [axis,h] using (continuous_id : Continuous (fun z : Circle => z))
  · simpa [axis,h] using (continuous_const : Continuous (fun _ : Circle => (1 : Circle)))

private theorem axis_no_atoms (i : ι) (ν : Measure Circle) (hn : ∀ z, ν {z} = 0) :
    NoAtoms (ν.map (axis i)) := by
  constructor
  intro z
  rw [Measure.map_apply (axis_cont i).measurable (measurableSet_singleton _)]
  refine measure_mono_null ?_ (hn (z i))
  intro x hx
  change axis i x = z at hx
  simp [← hx, axis]

private theorem phase_axis (i : ι) (z : Circle) (m : Times ι) :
    phase (axis i z) m = wave z (m i) := by
  rw [phase, prod_eq_single i]
  · simp [axis,wave]
  · intro j _ hj
    simp [axis,hj]
  · simp

private theorem phase_cont (x : Times ι) : Continuous (fun θ => phase θ x) := by
  apply continuous_finset_prod
  intro i _
  have h : Continuous (fun θ : ι → Circle => ((θ i ^ x i : Circle) : ℂ)) :=
    continuous_subtype_val.comp ((continuous_apply i).zpow _)
  simp_rw [coe_pow] at h
  exact h

private theorem axis_identity (i : ι) (ht : Pres μ T) (hg : Measurable g)
    (bg : ∀ x, ‖g x‖ ≤ 1) {ν : Measure Circle} [IsFiniteMeasure ν]
    (spec : ∀ p, corr2 μ T T g g p = ∫ z, corrWave z p ∂ν)
    {q : Times ι → ℝ} (hq : Law q) {w : Times ι → ℂ} (hw : ∀ m, ‖w m‖ ≤ 1) :
    wError μ q (fun m x => g ((T ^ m i) x)) w =
      ∫ θ, ‖weightedFourier q w θ‖^2 ∂ν.map (axis i) := by
  let F (m : Times ι) x := w m * g ((T ^ m i) x)
  let G (m : Times ι) θ := w m * phase θ m
  have mf m : Measurable (F m) := measurable_const.mul (hg.comp (ht _).measurable)
  have bf m x : ‖F m x‖ ≤ 1 := by
    unfold F
    rw [norm_mul]
    exact mul_le_one₀ (hw _) (norm_nonneg _) (bg _)
  have mg m : Measurable (G m) := measurable_const.mul (phase_cont m).measurable
  have bg' m θ : ‖G m θ‖ ≤ 1 := by
    unfold G
    rw [norm_mul, phase_norm, mul_one]
    exact hw m
  have eq : covariance μ F 0 = covariance (ν.map (axis i)) G 0 := by
    funext p
    let c := w p.1 * conj (w p.2)
    let b := (p.1 i, p.2 i)
    have h1 : covariance μ F 0 p = c * corr2 μ T T g g b := by
      unfold covariance corr2
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      simp only [F,b,c,sub_zero,map_mul]
      ring
    rw [h1,spec,← integral_const_mul]
    have hcont : Continuous (fun θ => (G p.1 θ - 0) * conj (G p.2 θ - 0)) := by
      have hc m : Continuous (G m) := continuous_const.mul (phase_cont m)
      exact ((hc _).sub continuous_const).mul
        (Complex.continuous_conj.comp ((hc _).sub continuous_const))
    rw [covariance, integral_map (axis_cont i).measurable.aemeasurable hcont.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards with z
    simp only [G,b,c,corrWave,sub_zero,map_mul,phase_axis]
    ring
  have h1 := square_identity (μ := μ) (q := q) hq mf bf 0
  have h2 := square_identity (μ := ν.map (axis i)) (q := q) hq mg bg' 0
  rw [eq] at h1
  simp only [sub_zero] at h1 h2
  exact Complex.ofReal_injective (h1.symm.trans h2)

/-- A one-coordinate continuous-spectrum estimate for arbitrary lattice
rank. No ergodicity or commutativity hypothesis is required. -/
theorem weighted_coordinate (hp : ∀ n, Law (ρ n)) (ac : CountableAC ρ)
    (i : ι) (ht : Pres μ T) (hg : Measurable g) (bg : ∀ x, ‖g x‖ ≤ 1)
    (ho : OffKronecker μ T g) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ w : Times ι → ℂ, (∀ m, ‖w m‖ ≤ 1) →
      wError μ (ρ n) (fun m x => g ((T ^ m i) x)) w < ε := by
  obtain ⟨ν,hν,hn,spec⟩ := ho.spectrum ht ⟨hg,1,zero_le_one,bg⟩
  letI := axis_no_atoms i ν hn
  filter_upwards [continuous_spectrum hp ac (ν.map (axis i)) ε he] with n h w hw
  rw [axis_identity i ht hg bg spec (hp n) hw]
  exact h w hw

/-- The one-slot uniform comparison under every countably absolutely
continuous sampling law. This proof does not use a joining implication. -/
theorem reduction_singleton [Unique ι] (hp : ∀ n, Law (ρ n)) (ac : CountableAC ρ)
    (hu : ∀ i, Pres μ (U i)) : Reduction μ U ρ := by
  intro f hf bf ε he
  refine weighted_telescope hp hu hf (fun _ => project_meas μ U _) bf
    (fun _ => project_bound μ U _) ?_ ε he
  intro v hv bv i eq δ hd
  have ho : OffKronecker μ (U i) (v i) := by rw [eq]; exact residual i (hf i) (bf i)
  have e : tensor U v = fun m x => v i ((U i ^ m i) x) := by
    funext m x
    rw [tensor, Fintype.prod_unique, Subsingleton.elim (default : ι) i]
  rw [e]
  exact weighted_coordinate hp ac i (hu i) (hv i) (bv i) ho δ hd

end Dynamics.JointRotation.Offset
end
end

-- Source module Dynamics.AdvanceMarkedModel
section
/-! A version of the profile criterion before projection. The initial
tensor is fixed by the minimal obstruction. The extension may depend
on the individual graph law, as may the active line spaces. -/

open MeasureTheory Filter Topology Finset
open scoped Classical InnerProductSpace
noncomputable section
namespace Dynamics.JointRotation
namespace Join

set_option synthInstance.maxSize 1024

variable {ι K I B : Type} [Fintype ι] [m₀ : MeasurableSpace K] [MeasurableSpace B]
  {g : PairTimes ι → ProbabilityMeasure (Slots ι → K)}
  {k : ProbabilityMeasure (Slots ι → K)} {τ : Measure B} {P : I → Set B} {b : B}
  {m : Measure K} {f : Tests ι K}

/-- Data on the extension before projecting any tests. The hypotheses
are pointwise in the parameter of the individual graph law. -/
def LiftedProfile (m : Measure K) (g : PairTimes ι → ProbabilityMeasure (Slots ι → K))
    (k : ProbabilityMeasure (Slots ι → K)) (τ : Measure B) (P : I → Set B) (b : B)
    (f : Tests ι K) : Prop :=
  ∃ (Y : Type) (_ : MeasurableSpace Y) (η : Measure Y) (_ : IsProbabilityMeasure η)
    (x : Y → K) (hx : MeasurePreserving x η m) (T : PairTimes ι → Slots ι → Y → Y)
    (γ : ProbabilityMeasure (Slots ι → Y))
    (V : Slots ι → I → Submodule ℂ (Lp ℂ 2 η))
    (ψ : Slots ι → I → Y → ℂ),
    (∀ a i, MeasurePreserving (T a i) η η) ∧
    (∀ a, MeasurePreserving (fun y i => x (T a i y)) η (g a : Measure (Slots ι → K))) ∧
    Sides η γ ∧
    MeasurePreserving (fun y i => x (y i)) (γ : Measure (Slots ι → Y))
      (k : Measure (Slots ι → K)) ∧
    SlotIdentity γ η x ∧ ActiveResponse γ x (fun i => activeSpan (V i) P b) ∧
    ∃ M : Slots ι → MeasurableSpace K, (∀ i, M i ≤ m₀) ∧ (∀ i, IsActiveField hx (M i) (activeSpan (V i) P b)) ∧
    (∀ i j l, j ≠ l → ∀ y ∈ V i j, ∀ z ∈ V i l, ⟪y,z⟫_ℂ = 0) ∧
    (∀ i j, BM (ψ i j)) ∧
    (∀ i j, b ∈ P j → ∃ p : Lp ℂ 2 η, p ∈ V i j ∧
      (∀ v ∈ V i j, (∫ y, ⟪v y,(m[f i|M i]) (x y) - ψ i j y⟫_ℂ ∂η) = 0) ∧
      ⇑p =ᵐ[η] ψ i j) ∧
    ∀ (E : Finset I) (w : Slots ι → I), (∀ j ∈ E, b ∈ P j) →
      0 < τ {y | ∀ j ∈ E, y ∈ P j} → (∀ i, w i ∈ E) →
      let H := fun a => ∫ y, ∏ i, ψ i (w i) (T a i y) ∂η
      CountablePieces H ∨ ∀ ε > 0, StateCover H ε

theorem LiftedProfile.model [IsProbabilityMeasure m]
    (h : LiftedProfile m g k τ P b f) (hf : ∀ i, BM (f i)) (hn : tensorValue f k ≠ 0) :
    ProfileModel g k τ P b := by
  obtain ⟨Y,mY,η,hη,x,hx,T,γ,V,ψ,hT,lift,hs,hγ,hid,ha,M,hm,field,orth,hψ,proj,c⟩ := h
  obtain ⟨u,hu,_,hn',hd⟩ :=
    projected_profiles hx hid ha hs hγ hm field orth hf hn proj
  exact ⟨u,Y,mY,η,hη,x,T,ψ,hu,hn',hx.measurable,hT,lift,hψ,hd,c⟩

end Join
end Dynamics.JointRotation
end
end

-- Source module Dynamics.AdvanceMarkedCriterion
section
/-! The general criterion with all test observables specified by the
original minimal obstruction. Only the extension and its line data are
requested at the individual law. -/

open MeasureTheory Filter Topology Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation
open Join
set_option synthInstance.maxSize 1024
variable {ι X : Type} [Fintype ι] {ρ : ℕ → Times ι → ℝ}
variable [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X}

namespace Join.Obstruction
variable (o : Obstruction μ U ρ)

/-- Original observables, extended by one outside the minimal support. -/
def sensors : Tests ι (Model U o.R) := padded o.s sensor

theorem sensors_bm (i : Slots ι) : BM (o.sensors i) := by
  by_cases hi : i ∈ o.s
  · have he : o.sensors i = sensor i := by funext y; simp [sensors,padded,hi]
    rw [he]
    refine ⟨(sensor_cont i).measurable,max o.R 0,le_max_right _ _,fun y => ?_⟩
    apply le_trans _ (le_max_left _ _)
    simpa only [sensor,dist_zero_right] using (Metric.mem_closedBall.mp (y i 1).property)
  have he : o.sensors i = fun _ => 1 := by funext y; simp [sensors,padded,hi]
  rw [he]
  exact ⟨measurable_const,1,zero_le_one,fun _ => by simp⟩

theorem sensors_tensor (k : ProbabilityMeasure (Slots ι → Model U o.R)) :
    tensorValue o.sensors k = ∫ y, o.test y ∂(k : Measure (Slots ι → Model U o.R)) := by
  apply integral_congr_ae
  filter_upwards with y
  unfold sensors padded test
  rw [← prod_filter]
  simp

/-- The remaining extension and cover input before any projections. -/
def HasLift : Prop :=
  letI : MeasurableSpace (ProbabilityMeasure (Slots ι → Model U o.R)) := borel _
  ∀ σ : Measure (ProbabilityMeasure (Slots ι → Model U o.R)), IsProbabilityMeasure σ →
    (∀ G : ProbabilityMeasure (Slots ι → Model U o.R) → ℂ, Continuous G →
      Tendsto (fun n => expect (twice (ρ n)) (fun p => G (o.graphs p))) (o.u : Filter ℕ)
        (𝓝 (∫ θ, G θ ∂σ))) →
    ∃ (B I : Type) (_ : MeasurableSpace B) (_ : Countable I)
      (τ : Measure B) (r : B → ProbabilityMeasure (Slots ι → Model U o.R))
      (P : I → Set B), MeasurePreserving r τ σ ∧
      ∀ᵐ b ∂τ, Occurs (fun n => twice (ρ n)) o.u o.graphs (r b) →
        (∫ y, o.test y ∂(r b : Measure (Slots ι → Model U o.R))) ≠ 0 →
        RobustProfiles τ P b →
        LiftedProfile (μ.map (encode U o.hb)) o.graphs (r b) τ P b o.sensors

theorem realized_of_lift (h : o.HasLift) : o.Realized := by
  letI : MeasurableSpace (ProbabilityMeasure (Slots ι → Model U o.R)) := borel _
  haveI : IsProbabilityMeasure (μ.map (encode U o.hb)) :=
    isProbabilityMeasure_map o.hc.aemeasurable
  intro σ hσ lim
  obtain ⟨B,I,mB,hI,τ,r,P,pr,h⟩ := h σ hσ lim
  refine ⟨B,I,mB,hI,τ,r,P,pr,?_⟩
  filter_upwards [h] with b hb
  intro occ hn hp
  exact (hb occ hn hp).model o.sensors_bm ((o.sensors_tensor _).trans_ne hn)

end Join.Obstruction

/-- Conditional criterion from lifted laws, response identities,
orthogonal summands, and covers for their individual terms. -/
theorem criterion_from_lifts (hl : ∀ n, Law (ρ n))
    (construct : Cancels ρ →
      ∀ {Y : Type} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
      (V : ι → Equiv.Perm Y), (∀ i, Ergodic (V i) ν) →
      (∀ i, Measurable ⇑(V i)⁻¹) → (∀ i j, Commute (V i) (V j)) →
      ∀ o : Obstruction ν V ρ, o.HasLift) :
    Global ρ ↔ Cancels ρ := by
  apply criterion_from_profiles hl
  intro hc Y _ ν _ V he hi co o
  exact o.realized_of_lift (construct hc ν V he hi co o)

end Dynamics.JointRotation
end
end

-- Source module Dynamics.AdvanceUniform
section
/-! The uniform reduction in Theorem B, conditional only on the joining
construction, and its unconditional one-transformation case. -/
open Filter MeasureTheory Topology Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation
open Join Offset
variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}

/-- No ergodicity or joining theorem is needed here. -/
theorem uniform_singleton [Unique ι] (hl : ∀ n, Law (ρ n)) (ac : CountableAC ρ)
    (hu : ∀ i, Pres μ (U i)) : UniformReduction μ U ρ :=
  (reduction_singleton hl ac hu).full hu

/-- Pair and pure tests force ordinary convergence unless a true initial
obstruction survives. This uses the small event estimate under AC. -/
theorem ordinary_of_transport (hl : ∀ n, Law (ρ n)) (ac : CountableAC ρ)
    (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (co : ∀ i j, Commute (U i) (U j)) (pair : PairTests μ U ρ) (pure : PureTests μ U ρ)
    (construct : Initial μ U ρ → LocalWitness ρ) : Ordinary μ U ρ := by
  intro f hf hb
  have bm (i) : BM (f i) := ⟨hf i,1,zero_le_one,hb i⟩
  refine first_of_doubled hl he hi bm hb ?_
  by_contra bad
  exact excludes_transport_ac hl ac (construct (initial hl he hi co pair pure bm bad))

theorem uniform_of_transport [IsSeparable μ]
    (hl : ∀ n, Law (ρ n)) (ac : CountableAC ρ)
    (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (co : ∀ i j, Commute (U i) (U j))
    (construct : ∀ r : ℕ → Times ι → ℝ, (∀ n, Law (r n)) → CountableAC r →
      PairTests μ U r → PureTests μ U r → Initial μ U r → LocalWitness r) :
    UniformReduction μ U ρ := by
  haveI : Fact ((1 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  haveI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  haveI : Fact ((1 : ENNReal) ≤ 2) := ⟨by norm_num⟩
  obtain ⟨ψ,hψ⟩ := system_tests he hi co
  refine uniform_of_flat hl ac ψ (fun j => Pres.of_ergodic (he j) (hi j)) co ?_
  intro r hr ar flat
  obtain ⟨pair,pure⟩ := hψ r hr ar flat
  exact ordinary_of_transport hr ar he hi co pair pure (construct r hr ar pair pure)

/-- The same remaining joining construction controls (3) and the
sufficiency direction of the global Fourier criterion. -/
def BuildsLifts (μ : Measure X) [IsProbabilityMeasure μ] (U : ι → Equiv.Perm X) : Prop :=
  ∀ r : ℕ → Times ι → ℝ, (∀ n, Law (r n)) → CountableAC r →
    PairTests μ U r → PureTests μ U r → ∀ o : Obstruction μ U r, o.HasLift

theorem uniform_of_lifts [IsSeparable μ]
    (hl : ∀ n, Law (ρ n)) (ac : CountableAC ρ)
    (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (co : ∀ i j, Commute (U i) (U j)) (construct : BuildsLifts μ U) :
    UniformReduction μ U ρ := by
  refine uniform_of_transport hl ac he hi co ?_
  intro r hr ar pair pure h
  obtain ⟨o⟩ := h.obstruction hr he hi co
  exact o.witness hr (o.realized_of_lift (construct r hr ar pair pure o))

theorem unweighted_of_lifts
    (hl : ∀ n, Law (ρ n)) (hc : Cancels ρ)
    (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (co : ∀ i j, Commute (U i) (U j)) (construct : BuildsLifts μ U)
    (f : ι → X → ℂ) (hf : ∀ i, BM (f i)) :
    Tendsto (fun n => ∫ x, ‖average (ρ n) U f x - ∏ i, ∫ y, f i y ∂μ‖ ^ 2 ∂μ)
      atTop (𝓝 0) := by
  have pair : PairTests μ U ρ := fun i j ne x y hx hy =>
    ((pair_spectra μ U he hi co i j ne x y hx hy).limit hl hc).2
  have pure := pure_of_control hl (μ := μ) (U := U) (fun z _ => hc z) he hi
  have ac := countableAC_of_cancel hl hc
  have hu j := Pres.of_ergodic (he j) (hi j)
  choose c v _ hv bv eq using fun i => normalize_bm (hf i)
  have lim : Good μ ρ U v := by
    refine first_of_doubled hl he hi (fun i => ⟨hv i,1,zero_le_one,bv i⟩) bv ?_
    by_contra bad
    obtain ⟨o⟩ := (initial hl he hi co pair pure
      (f := v) (fun i => ⟨hv i,1,zero_le_one,bv i⟩) bad).obstruction hl he hi co
    exact excludes_transport hl hc (o.witness hl (o.realized_of_lift (construct ρ hl ac pair pure o)))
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

end Dynamics.JointRotation
end
end

-- Source module Dynamics.AdvanceCompactCoding
section
/-! Transfer of ordinary convergence on a compact model to arbitrary
measurable source spaces. All translated differences of one tuple are
seen on the same model. -/
open MeasureTheory Filter Topology Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join

variable {ι X : Type} [Fintype ι] {U : ι → Equiv.Perm X}

def action (U : ι → Equiv.Perm X) : group U →* Equiv.Perm (Model U 1) where
  toFun g :=
    { toFun := shift g
      invFun := shift g⁻¹
      left_inv := fun y => by rw [← shift_mul,inv_mul_cancel]; funext i h; simp [shift]
      right_inv := fun y => by rw [← shift_mul,mul_inv_cancel]; funext i h; simp [shift] }
  map_one' := by ext y i g; simp [shift]
  map_mul' g h := Equiv.ext (fun y => shift_mul g h y)

def coded (U : ι → Equiv.Perm X) (j : ι) := action U (generator U j)

omit [Fintype ι] in
theorem coded_commute (co : ∀ i j, Commute (U i) (U j)) (i j : ι) :
    Commute (coded U i) (coded U j) := by
  have c : Commute (generator U i) (generator U j) := Subtype.ext (co i j)
  exact c.map (action U)

omit [Fintype ι] in
theorem coded_cont (i : ι) : Continuous (coded U i) := shift_cont _

omit [Fintype ι] in
theorem coded_inv_cont (i : ι) : Continuous ⇑(coded U i)⁻¹ := shift_cont _

variable [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {v : Tests ι X} {hb : ∀ j x, ‖v j x‖ ≤ 1}

omit [IsProbabilityMeasure μ] in
theorem coded_ergodic (hm : Measurable (encode U hb)) {i : ι} (he : Ergodic (U i) μ) :
    Ergodic (coded U i) (μ.map (encode U hb)) := by
  have mp : MeasurePreserving (encode U hb) μ (μ.map (encode U hb)) := ⟨hm,rfl⟩
  have eq : Function.Semiconj (encode U hb) (U i) (coded U i) := fun _ => rfl
  have med := (coded_cont (U := U) i).measurable
  refine ⟨⟨med,?_⟩,mp.preErgodic_of_preErgodic_conjugate he.toPreErgodic eq⟩
  rw [Measure.map_map med hm,← eq.comp_eq,← Measure.map_map hm he.toMeasurePreserving.measurable,
    he.toMeasurePreserving.map_eq]

omit [Fintype ι] [MeasurableSpace X] in
theorem coded_iter (hb : ∀ j x, ‖v j x‖ ≤ 1) (i : ι) (n : ℤ) (x : X) :
    (coded U i ^ n) (encode U hb x) = encode U hb ((U i ^ n) x) := by
  rw [coded,← map_zpow]
  change shift (R := 1) (generator U i ^ n) (encode U hb x) = encode U hb ((U i ^ n) x)
  rw [← enc_shift, Subgroup.coe_zpow]
  rfl

omit [IsProbabilityMeasure μ] in
theorem coded_err (hm : Measurable (encode U hb))
    (hu : ∀ i, Pres (μ.map (encode U hb)) (coded U i))
    {f : ι → Model U 1 → ℂ} (hf : ∀ i, BM (f i)) {q : Times ι → ℝ} (hq : Law q) :
    err (μ.map (encode U hb)) q (coded U) f = err μ q U (fun j => f j ∘ encode U hb) := by
  have hm' := ((hq.bm hu hf).1.sub (measurable_const (a := target (μ.map (encode U hb)) f))).norm
  have ht : target (μ.map (encode U hb)) f = target μ (fun j => f j ∘ encode U hb) := by
    apply prod_congr rfl
    intro i _
    exact integral_map hm.aemeasurable (hf i).1.aestronglyMeasurable
  unfold err
  rw [integral_map hm.aemeasurable hm'.aestronglyMeasurable,ht]
  simp only [average,coded_iter,Function.comp_apply]

end Dynamics.JointRotation.Join
end
end

-- Source module Dynamics.AdvanceFlagship
section
/-! A common conditional endpoint for Theorem A and equation (3) of
Theorem B. Only compact metrizable shift models with continuous
invertible dynamics need the joining construction. -/
open MeasureTheory Filter Topology Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation
open Join Diagonal Offset
set_option synthInstance.maxSize 1024
variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}

/-- The outstanding construction in Theorem D, specialized to coded
systems. The source probability space can be arbitrary. -/
def ShiftLifts (ι : Type) [Fintype ι] : Prop :=
  ∀ {Y : Type} (V : ι → Equiv.Perm Y), (∀ i j, Commute (V i) (V j)) →
    ∀ (ν : Measure (Model V 1)) [IsProbabilityMeasure ν],
    (∀ i, Ergodic (coded V i) ν) → BuildsLifts ν (coded V)

/-- The offset group can depend on the input tuple. It is chosen before
any difference indices and before any of the auxiliary laws. -/
theorem tuple_offsets (construct : ShiftLifts ι)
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
  have ord : Ordinary ν (coded U) r := by
    apply ordinary_of_transport hr ac ee ii (coded_commute co) pair pure
    intro h
    obtain ⟨o⟩ := h.obstruction hr ee ii (coded_commute co)
    exact o.witness hr (o.realized_of_lift (construct U co ν ee r hr ac pair pure o))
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

theorem criterion_from_shifts (hl : ∀ n, Law (ρ n)) (construct : ShiftLifts ι) :
    Global ρ ↔ Cancels ρ := by
  refine ⟨necessity,?_⟩
  intro hc Y _ ν _ V he hi co f hf hb
  obtain ⟨ψ,hψ⟩ := tuple_offsets construct he hi co hf hb
  exact (hψ ρ hl (countableAC_of_cancel hl hc) ((torusRotation ψ).flat hl hc)).1.sq
    hl (fun j => Pres.of_ergodic (he j) (hi j)) (fun i => ⟨hf i,1,zero_le_one,hb i⟩)

theorem uniform_from_shifts (hl : ∀ n, Law (ρ n)) (ac : CountableAC ρ)
    (construct : ShiftLifts ι)
    (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (co : ∀ i j, Commute (U i) (U j)) : UniformReduction μ U ρ := by
  have hu j := Pres.of_ergodic (he j) (hi j)
  refine Reduction.full ?_ hu
  intro g hg bg ε hε
  refine weighted_telescope hl hu hg (fun i => project_meas μ U _) bg
    (fun i => project_bound μ U _) ?_ ε hε
  intro v hv bv i eq δ hδ
  have ho : OffKronecker μ (U i) (v i) := by rw [eq]; exact residual i (hg i) (bg i)
  obtain ⟨ψ,hψ⟩ := tuple_offsets construct he hi co hv bv
  refine weighted_of_rotations (F := tensor U v) hl ac torusRotation ψ
    (tensor_measurable (fun j => (he j).toMeasurePreserving.measurable) hi hv)
    (tensor_bound bv) ?_ δ hδ
  intro r hr ar fr
  exact energy_limit hr hu (hu i) (co i) hv bv ((hψ r hr ar fr).2 i) i
    (ho.spectrum (hu i) ⟨hv i,1,zero_le_one,bv i⟩).dispersed

end Dynamics.JointRotation
end
end
