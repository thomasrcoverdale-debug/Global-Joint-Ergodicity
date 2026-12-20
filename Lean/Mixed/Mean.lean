import Mathlib.Analysis.InnerProductSpace.MeanErgodic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.MeasurableSpace.Invariants

/-! # The invariant conditional mean without invertibility

The Koopman operator is an isometry even when it is not onto. An a.e.
fixed vector has a pointwise invariant version by taking its limit along
the forward orbit. This identifies the Hilbert projection and permits
averages starting at time one.
-/

open MeasureTheory Filter Topology MeasurableSpace Finset
noncomputable section
namespace Mixed
variable {X : Type} [MeasurableSpace X] {μ : Measure X} {T : X → X}

lemma invariant_version (ht : MeasurePreserving T μ μ) (w : Lp ℝ 2 μ)
    (hw : (fun x => w (T x)) =ᵐ[μ] w) :
    AEStronglyMeasurable[invariants T] w μ := by
  let u (n : ℕ) (x : X) := w (T^[n] x)
  let g (x : X) := limUnder atTop (fun n => u n x)
  have mg : StronglyMeasurable g := StronglyMeasurable.limUnder
    (f := u) (fun n => (Lp.stronglyMeasurable w).comp_measurable (ht.iterate n).measurable)
  have hg : g ∘ T = g := by
    funext x
    change lim (Filter.map ((fun n => u n x) ∘ (fun n : ℕ => n + 1)) atTop) =
      lim (Filter.map (fun n => u n x) atTop)
    rw [← Filter.map_map, map_add_atTop_eq_nat]
  have mgi : Measurable[invariants T] g := measurable_invariants_dom.mpr
    ⟨mg.measurable,fun s _ => by rw [hg]⟩
  refine ⟨g, mgi.stronglyMeasurable, ?_⟩
  have he (n : ℕ) : u n =ᵐ[μ] w := by
    induction n with
    | zero => exact EventuallyEq.rfl
    | succ n ih =>
      exact (ih.comp_tendsto ht.quasiMeasurePreserving.tendsto_ae).trans hw
  filter_upwards [ae_all_iff.mpr he] with x hx
  exact ((tendsto_const_nhds (x := w x) (f := atTop (α := ℕ))).congr
    (fun n => (hx n).symm)).limUnder_eq.symm

lemma condExp_fixed (f : X → ℝ) (T : X → X) (x : X) :
    μ[f|invariants T] (T x) = μ[f|invariants T] x := by
  have h : Measurable[invariants T] μ[f|invariants T] :=
    stronglyMeasurable_condExp.measurable
  have q := (measurable_invariants_dom.mp h).2 _ (measurableSet_singleton (μ[f|invariants T] x))
  exact (Set.ext_iff.mp q x).mpr rfl

variable [IsProbabilityMeasure μ]

theorem meanL1 (ht : MeasurePreserving T μ μ) (f : X → ℝ) (hf : Measurable f)
    (bf : ∃ C : ℝ, ∀ x, |f x| ≤ C) :
    Tendsto (fun N : ℕ => ∫ x, |(∑ n ∈ range N, f (T^[n+1] x)) / (N:ℝ) -
      μ[f|MeasurableSpace.invariants T] x| ∂μ) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := bf
  have mf : MemLp f 2 μ := MemLp.of_bound hf.aestronglyMeasurable C
    (ae_of_all μ fun x => by rw [Real.norm_eq_abs]; exact hC x)
  let F := mf.toLp f
  let G : Lp ℝ 2 μ := condExpL2 ℝ ℝ (invariants_le T) F
  have eg : G =ᵐ[μ] μ[f|invariants T] :=
    mf.condExpL2_ae_eq_condExp (𝕜 := ℝ) (invariants_le T)
  let U := Lp.compMeasurePreservingₗᵢ ℝ T ht (p := 2) (E := ℝ)
  let A := U.toContinuousLinearMap
  have ha (v : Lp ℝ 2 μ) : A v =ᵐ[μ] (fun x => v (T x)) :=
    Lp.coeFn_compMeasurePreserving v ht
  have hG : A G = G := by
    apply Lp.ext
    filter_upwards [ha G, ht.quasiMeasurePreserving.ae eg, eg] with x hx h₁ h₂
    exact hx.trans (h₁.trans ((condExp_fixed f T x).trans h₂.symm))
  have proj : ((LinearMap.eqLocus A 1).orthogonalProjection F : Lp ℝ 2 μ) = G := by
    refine Submodule.eq_orthogonalProjection_of_mem_of_inner_eq_zero hG ?_
    intro w hw
    have eq : A w = w := hw
    have he := ha w
    rw [eq] at he
    rw [inner_sub_left, sub_eq_zero]
    exact (inner_condExpL2_eq_inner_fun (𝕜 := ℝ) (invariants_le T) F w
      (invariant_version ht w he.symm)).symm
  have hav := A.tendsto_birkhoffAverage_orthogonalProjection U.norm_toContinuousLinearMap_le F
  rw [proj] at hav
  have hs := (A.continuous.tendsto G).comp hav
  rw [hG] at hs
  have hiter (n : ℕ) : A^[n] F =ᵐ[μ] (fun x => f (T^[n] x)) := by
    induction n with
    | zero => exact mf.coeFn_toLp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (ha _).trans (ih.comp_tendsto ht.quasiMeasurePreserving.tendsto_ae)
  have hsum (N : ℕ) : (∑ n ∈ range N, A^[n] F : Lp ℝ 2 μ) =ᵐ[μ]
      (fun x => ∑ n ∈ range N, f (T^[n] x)) := by
    induction N with
    | zero => simpa only [range_zero, sum_empty] using (Lp.coeFn_zero ℝ 2 μ)
    | succ N ih =>
      simp only [sum_range_succ]
      filter_upwards [Lp.coeFn_add (∑ n ∈ range N, A^[n] F) (A^[N] F), ih, hiter N]
        with x eq hx hy
      exact eq.trans (congrArg₂ (· + ·) hx hy)
  let H (N : ℕ) := A (birkhoffAverage ℝ A id N F) - G
  have htend : Tendsto (fun N => ‖H N‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero] using (hs.sub tendsto_const_nhds (b := G)).norm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend
    (fun _ => integral_nonneg fun _ => abs_nonneg _) ?_
  intro N
  have hn : (∫ x, ‖H N x‖ ∂μ) ≤ ‖H N‖ := by
    rw [integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable _),
      ← eLpNorm_one_eq_lintegral_enorm, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
      (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) (Lp.aestronglyMeasurable _))
  refine le_of_eq_of_le (integral_congr_ae ?_) hn
  let B := birkhoffAverage ℝ A id N F
  have be : B =ᵐ[μ] (fun x => (∑ n ∈ range N, f (T^[n] x)) / (N:ℝ)) := by
    filter_upwards [Lp.coeFn_smul (N:ℝ)⁻¹ (∑ n ∈ range N, A^[n] F),hsum N]
      with x h hx
    refine h.trans ?_
    simp only [Pi.smul_apply, smul_eq_mul, hx, div_eq_mul_inv, mul_comm]
  filter_upwards [Lp.coeFn_sub (A B) G, ha B, ht.quasiMeasurePreserving.ae be, eg] with x h e u v
  change _ = ‖(A B - G) x‖
  rw [Real.norm_eq_abs, h, Pi.sub_apply, e, u, v]
  rfl

end Mixed
