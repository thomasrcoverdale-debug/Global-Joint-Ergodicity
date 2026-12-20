import Dynamics.FifthAlternate
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! # Spectral separation on the two sides of a cut

A singular pair of block spectra admits a common trigonometric filter
whose cost is arbitrarily small. We approximate the indicator of a
separating Borel set in L² of the sum of the two spectral measures.
-/
open Filter Topology Finset MeasureTheory
open scoped ComplexConjugate InnerProductSpace Classical
noncomputable section
namespace Dynamics.JointRotation.Join
open PowerTest Convergence Diagonal
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 900000
local instance measAlt : MeasurableSpace Circle := borel Circle
local instance borelAlt : BorelSpace Circle := ⟨rfl⟩

namespace SpectralCut

def character (n : ℤ) : C(Circle,ℂ) :=
  ⟨fun z => (z:ℂ)^n, by
    simp only [← coe_pow]
    exact continuous_subtype_val.comp (continuous_id.zpow n)⟩

def polynomials : StarSubalgebra ℂ C(Circle,ℂ) where
  toSubalgebra := Algebra.adjoin ℂ (Set.range character)
  star_mem' := by
    show Algebra.adjoin ℂ (Set.range character) ≤ star (Algebra.adjoin ℂ (Set.range character))
    refine Algebra.adjoin_le ?_
    rintro - ⟨n,rfl⟩
    refine Algebra.subset_adjoin ⟨-n,?_⟩
    ext1 z
    change (z:ℂ)^(-n) = conj ((z:ℂ)^n)
    rw [← coe_pow,← coe_pow,zpow_neg,Circle.coe_inv_eq_conj]

theorem dense : (Submodule.span ℂ (Set.range character)).topologicalClosure = ⊤ := by
  have span : polynomials.toSubalgebra.toSubmodule = Submodule.span ℂ (Set.range character) := by
    apply Algebra.adjoin_eq_span_of_subset
    refine Set.Subset.trans ?_ Submodule.subset_span
    intro x hx
    refine Submonoid.closure_induction (fun _ => id) ⟨0,?_⟩ ?_ hx
    · ext1 z
      exact zpow_zero (z:ℂ)
    · rintro - - - - ⟨k,rfl⟩ ⟨a,rfl⟩
      refine ⟨k+a,?_⟩
      ext1 z
      exact zpow_add₀ (Circle.coe_ne_zero z) k a
  have sep : polynomials.SeparatesPoints := by
    intro x y hxy
    refine ⟨_,⟨character 1,Algebra.subset_adjoin ⟨1,rfl⟩,rfl⟩,?_⟩
    change (x:ℂ)^(1:ℤ) ≠ (y:ℂ)^(1:ℤ)
    simpa only [zpow_one] using Circle.coe_injective.ne hxy
  rw [← span]
  exact congr_arg (Subalgebra.toSubmodule <| StarSubalgebra.toSubalgebra ·)
    (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ sep)

def poly (F : Finset ℤ) (w : ℤ → ℂ) : C(Circle,ℂ) := ∑ a ∈ F, w a • character a
abbrev realize (σ : Measure Circle) [IsFiniteMeasure σ] :=
  ContinuousMap.toLp (E := ℂ) 2 σ ℂ

theorem approximate (σ : Measure Circle) [IsFiniteMeasure σ]
    (v : Lp ℂ 2 σ) {ε : ℝ} (he : 0 < ε) :
    ∃ (F : Finset ℤ) (w : ℤ → ℂ), 0 ∈ F ∧ dist v (realize σ (poly F w)) < ε := by
  have cl := (ContinuousMap.toLp_denseRange ℂ σ ℂ (show (2:ENNReal) ≠ ⊤ by simp)
    ).topologicalClosure_map_submodule dense
  have mem : v ∈ closure (↑((Submodule.span ℂ (Set.range character)).map
      (realize σ).toLinearMap) : Set (Lp ℂ 2 σ)) := by
    rw [← Submodule.topologicalClosure_coe,cl]
    exact trivial
  obtain ⟨y,⟨p,hp,rfl⟩,dy⟩ := Metric.mem_closure_iff.mp mem ε he
  obtain ⟨w,rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hp
  refine ⟨insert 0 w.support,w,mem_insert_self _ _,?_⟩
  have eq : poly (insert 0 w.support) w = w.sum (fun a c => c • character a) := by
    unfold poly Finsupp.sum
    by_cases h : 0 ∈ w.support
    · rw [insert_eq_of_mem h]
    · rw [sum_insert h, Finsupp.not_mem_support_iff.mp h,zero_smul,zero_add]
  rw [eq]
  exact dy

theorem complement (F : Finset ℤ) (h : 0 ∈ F) (w : ℤ → ℂ) (z : Circle) :
    poly F (complementWeight w) z = 1 - poly F w z := by
  simp only [poly,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,
    complementWeight,sub_mul,ite_mul,one_mul,zero_mul,sum_sub_distrib,sum_ite_eq',if_pos h]
  change (z:ℂ)^(0:ℤ) - _ = _
  rw [zpow_zero]


/-- Mutually singular measures can be separated with arbitrarily small
sum of the two filter norms. -/
theorem separate {σ τ : Measure Circle} [IsFiniteMeasure σ] [IsFiniteMeasure τ]
    (h : σ ⟂ₘ τ) {ε : ℝ} (he : 0 < ε) :
    ∃ (F : Finset ℤ) (w : ℤ → ℂ), 0 ∈ F ∧
      ‖realize σ (poly F w)‖ + ‖realize τ (poly F (complementWeight w))‖ < ε := by
  obtain ⟨s,hs,hσ,hτ⟩ := h
  let v := indicatorConstLp 2 hs (measure_ne_top (σ+τ) s) (1:ℂ)
  obtain ⟨F,w,hF,dist⟩ := approximate (σ+τ) v (half_pos he)
  let p := poly F w
  let q := poly F (complementWeight w)
  let g := s.indicator (fun _ => (1:ℂ))
  let D (z) := ‖g z - p z‖ ^ 2
  have left : D =ᵐ[σ] fun z => ‖p z‖^2 := by
    have h : ∀ᵐ z ∂σ, z ∉ s := by simpa [ae_iff] using hσ
    filter_upwards [h] with z hz
    simp [D,g,hz]
  have right : D =ᵐ[τ] fun z => ‖q z‖^2 := by
    have h : ∀ᵐ z ∂τ, z ∈ s := hτ
    filter_upwards [h] with z hz
    simp [D,g,hz,p,q,complement F hF]
  have di : Integrable D σ :=
    (p.continuous.norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _ ) |>.congr left.symm
  have dj : Integrable D τ :=
    (q.continuous.norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _ ) |>.congr right.symm
  have dv : ⇑(v - realize (σ+τ) p) =ᵐ[σ+τ] fun z => g z - p z := by
    have ev : ⇑v =ᵐ[σ+τ] g := indicatorConstLp_coeFn
    filter_upwards [Lp.coeFn_sub v (realize (σ+τ) p),ev,
      p.coeFn_toLp (p := 2) (𝕜 := ℂ) (σ+τ)] with z hz ez fz
    simp only [hz,Pi.sub_apply,ez,fz,realize]
  have norm : ‖v - realize (σ+τ) p‖^2 = ‖realize σ p‖^2 + ‖realize τ q‖^2 := by
    rw [square_norm dv,square_norm (p.coeFn_toLp (p := 2) (𝕜 := ℂ) σ),
      square_norm (q.coeFn_toLp (p := 2) (𝕜 := ℂ) τ)]
    exact (integral_add_measure di dj).trans (congrArg₂ (· + ·)
      (integral_congr_ae left) (integral_congr_ae right))
  refine ⟨F,w,hF,?_⟩
  rw [dist_eq_norm] at dist
  change ‖realize σ p‖ + ‖realize τ q‖ < ε
  have d : ‖v - realize (σ+τ) p‖ < ε/2 := dist
  nlinarith [norm_nonneg (v - realize (σ+τ) p),sq_nonneg (‖realize σ p‖ - ‖realize τ q‖)]

end SpectralCut
open SpectralCut

variable {ι X : Type} [MeasurableSpace X] {μ : Measure X} {T : Equiv.Perm X}
    {v : Tests ι X} {t b : Finset (Slots ι)} {d : ℤ → ℤ}

/-- The spectral measure specified by the scalar correlation products
of a block. The sign map allows reflection of one block's frequencies. -/
def BlockSpectrum (μ : Measure X) (T : Equiv.Perm X) (v : Tests ι X)
    (t : Finset (Slots ι)) (d : ℤ → ℤ) (σ : Measure Circle) : Prop :=
  ∀ k a : ℤ, (∏ j ∈ t, ∫ x, v j ((T ^ d a) x) * conj (v j ((T ^ d k) x)) ∂μ) =
    ∫ z, (z:ℂ)^a * conj ((z:ℂ)^k) ∂σ

theorem BlockSpectrum.cost {σ : Measure Circle} [IsFiniteMeasure σ]
    (h : BlockSpectrum μ T v t d σ) (F : Finset ℤ) (w : ℤ → ℂ) :
    filterCost μ T v t F w d = ‖realize σ (SpectralCut.poly F w)‖ := by
  let P := realize σ (SpectralCut.poly F w)
  have e : ⟪P,P⟫_ℂ = ∑ k ∈ F, ∑ a ∈ F, w a * (conj (w k) *
      ∏ j ∈ t, ∫ x, v j ((T ^ d a) x) * conj (v j ((T ^ d k) x)) ∂μ) := by
    unfold BlockSpectrum at h
    simp only [P,SpectralCut.poly,realize,map_sum,map_smul,sum_inner,inner_sum,inner_smul_right,
      inner_smul_left,ContinuousMap.inner_toLp,h,mul_sum]
    rw [sum_comm]
    rfl
  rw [filterCost,← e,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _),Real.sqrt_sq (norm_nonneg _)]

variable [Fintype ι] [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X}
  {u : Ultrafilter ℕ} {ρ : ℕ → Times ι → ℝ} {s : Finset (Slots ι)}

/-- Every cut of a minimal nonzero signal must have overlapping spectra. -/
theorem Minimal.spectral_overlap (hs : Minimal μ U ρ u s) (hl : ∀ r, Law (ρ r))
    (hu : ∀ i, Pres μ (U i)) (co : ∀ i j, Commute (U i) (U j))
    (hv : ∀ j, Measurable (v j)) (bv : ∀ j x, ‖v j x‖ ≤ 1)
    (nz : moment μ U ρ u s v ≠ 0)
    (ht : t ⊂ s) (hB : b ⊂ s) (disj : Disjoint t b) (union : t ∪ b = s)
    (i : ι) {σ τ : Measure Circle} [IsFiniteMeasure σ] [IsFiniteMeasure τ]
    (left : BlockSpectrum μ (U i) v t id σ)
    (right : BlockSpectrum μ (U i) v b Neg.neg τ) : ¬ σ ⟂ₘ τ := by
  intro bad
  obtain ⟨F,w,hF,lt⟩ := separate bad (norm_pos_iff.mpr nz)
  rw [← left.cost,← right.cost] at lt
  exact (not_le_of_gt lt) (hs.cut_bound hl hu co hv bv ht hB disj union i F hF w)

end Dynamics.JointRotation.Join
