import Dynamics.AdvanceOrthogonal

/-! An unconditional class of weighted tests. A tuple can be reduced by
taking differences as many times as required, provided there is a marked
Kronecker-orthogonal input at each step. The last test can have one
completely arbitrary observable. The hypotheses are independent of the law. -/
open Filter MeasureTheory Topology Finset
open scoped ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation.Diagonal
open Join
variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {ρ : ℕ → Times ι → ℝ} {U : ι → Equiv.Perm X} {f : ι → X → ℂ} {T : Equiv.Perm X}

theorem OffKronecker.mean_zero {g : X → ℂ} (ho : OffKronecker μ T g) (ht : Pres μ T) :
    (∫ x, g x ∂μ) = 0 := by
  have hp : MeasurePreserving T μ μ := by simpa using ht 1
  have h : MemLp (fun _ : X => (1:ℂ)) 2 μ := memLp_const _
  let v := h.toLp _
  have hv : ∀ᵐ x ∂μ, v x = 1 := h.coeFn_toLp
  have he : ∀ᵐ x ∂μ, v (T x) = ((1:Circle):ℂ) * v x := by
    filter_upwards [hv,hp.quasiMeasurePreserving.tendsto_ae.eventually hv] with x hx hy
    simpa only [hx,Circle.coe_one,one_mul] using hy
  have hz := ho 1 v he
  have eq : (∫ x, v x * conj (g x) ∂μ) = ∫ x, conj (g x) ∂μ :=
    integral_congr_ae (hv.mono (fun _ hx => by simp only [hx,one_mul]))
  rwa [eq,integral_conj,map_eq_zero] at hz

/-- The membership rules test functions and transformations only. -/
inductive Descent (μ : Measure X) (U : ι → Equiv.Perm X) : (ι → X → ℂ) → Prop
  | last {f} (i : ι) (ha : ∀ j, j ≠ i → Approx μ (U j) (f j)) : Descent μ U f
  | step {f} (i : ι) (ho : OffKronecker μ (U i) (f i))
      (hd : ∀ b, Descent μ U (diff (U i) f b)) : Descent μ U f

theorem weighted_of_differences (hl : ∀ n, Law (ρ n)) (hu : ∀ j, Pres μ (U j))
    (ht : Pres μ T) (co : ∀ j, Commute T (U j)) (hf : ∀ j, Measurable (f j))
    (hb : ∀ j x, ‖f j x‖ ≤ 1) (hd : ∀ b, Good μ ρ U (diff T f b))
    (i : ι) (ho : OffKronecker μ T (f i)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ w : Times ι → ℂ, (∀ x, ‖w x‖ ≤ 1) →
      wError μ (ρ n) (tensor U f) w < ε := by
  have hm (j) : Measurable ⇑(U j) := by simpa using (hu j 1).measurable
  have hi (j) : Measurable ⇑(U j)⁻¹ := by simpa using (hu j (-1)).measurable
  exact uniform_weights (ρ := ρ) hl (tensor_measurable hm hi hf) (tensor_bound hb)
    (energy_limit hl hu ht co hf hb hd i
      (ho.spectrum ht ⟨hf i,1,zero_le_one,hb i⟩).dispersed) ε hε

theorem Descent.good (d : Descent μ U f) (hl : ∀ n, Law (ρ n)) (hc : Cancels ρ)
    (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (co : ∀ i j, Commute (U i) (U j)) (hf : ∀ i, Measurable (f i))
    (hb : ∀ i x, ‖f i x‖ ≤ 1) : Good μ ρ U f := by
  have hu j := Pres.of_ergodic (he j) (hi j)
  induction d with
  | @last g i ha =>
    have hg (j) : BM (g j) := ⟨hf j,1,zero_le_one,hb j⟩
    exact first_of_doubled hl he hi hg hb ((doubled_iff hl he hi hf hb).mpr
      (one_arbitrary hl hc he hi i hg ha))
  | @step g i ho _ ih =>
    have hg (j) : BM (g j) := ⟨hf j,1,zero_le_one,hb j⟩
    have ht : target μ g = 0 := prod_eq_zero (mem_univ i) (ho.mean_zero (hu i))
    refine good_of_square hl hu hg ht fun ε hε => ?_
    have hd b := ih b (fun j => (diff_bm (hu i) hf hb b j).1) (diff_bound _ hb _)
    filter_upwards [weighted_of_differences hl hu (hu i) (co i) hf hb hd i ho ε hε] with n hn
    exact hn _ (fun _ => (norm_one).le)

/-- The weighted estimate permits arbitrary bounded scalar weights for
each sample size. The proof uses no global convergence assumption. -/
theorem weighted_descent (hl : ∀ n, Law (ρ n)) (hc : Cancels ρ)
    (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (co : ∀ i j, Commute (U i) (U j)) (hf : ∀ i, Measurable (f i))
    (hb : ∀ i x, ‖f i x‖ ≤ 1) (i : ι) (ho : OffKronecker μ (U i) (f i))
    (d : ∀ b, Descent μ U (diff (U i) f b))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ w : Times ι → ℂ, (∀ x, ‖w x‖ ≤ 1) →
      wError μ (ρ n) (tensor U f) w < ε := by
  have hu j := Pres.of_ergodic (he j) (hi j)
  exact weighted_of_differences hl hu (hu i) (co i) hf hb
    (fun b => (d b).good hl hc he hi co (fun j => (diff_bm (hu i) hf hb b j).1)
      (diff_bound _ hb b)) i ho ε hε

/-- Full unweighted conclusion for the recursive class. -/
theorem Descent.convergence (d : Descent μ U f) (hl : ∀ n, Law (ρ n)) (hc : Cancels ρ)
    (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (co : ∀ i j, Commute (U i) (U j)) (hf : ∀ i, Measurable (f i))
    (hb : ∀ i x, ‖f i x‖ ≤ 1) :
    Tendsto (fun n => ∫ x, ‖average (ρ n) U f x - ∏ i, ∫ y, f i y ∂μ‖ ^ 2 ∂μ)
      atTop (𝓝 0) :=
  (d.good hl hc he hi co hf hb).sq hl (fun i => Pres.of_ergodic (he i) (hi i))
    (fun i => ⟨hf i,1,zero_le_one,hb i⟩)

end Dynamics.JointRotation.Diagonal
