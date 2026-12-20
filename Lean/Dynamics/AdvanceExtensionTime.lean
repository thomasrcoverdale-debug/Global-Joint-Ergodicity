import Dynamics.AdvanceExtensionFaces

/-! Conditional faces for arbitrary frozen words, and simultaneous time
invariance of the state with trivial action on the global label. -/

open MeasureTheory Filter Topology TopologicalSpace ProbabilityTheory
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Ordered

theorem avg_zero {P : Type} (q : ℕ → P → ℝ) (u : Ultrafilter ℕ) (n : ℕ) :
    avg q u n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [avg]
    have h : limUnder (u : Filter ℕ) (fun k => expect (q k) (fun _ => 0)) = 0 :=
      (tendsto_const_nhds.congr fun _ => by simp [expect]).limUnder_eq
    simp only [h,ih]

variable {ι X K : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}
  [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K] [CompactSpace K]
  [MetrizableSpace K] [SecondCountableTopology K] {code : X → K}
  {u : Ultrafilter ℕ} {m n : ℕ}

attribute [local instance high] labelMeas labelBorel labelCompact labelMetric

variable {hu : ∀ i, Pres μ (U i)} {hc : Measurable code}
    {σ : Measure (Label ι K n)} {τ : Measure (Label ι K m)}

theorem Dist.on_atoms (hσ : Dist hu hc ρ u σ)
    {Z : Type} [MetricSpace Z] {f g : Label ι K n → Z}
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ a, f (atom hu hc a) = g (atom hu hc a)) : f =ᵐ[σ] g := by
  haveI := hσ.1
  have he := hσ.2 _ (Complex.continuous_ofReal.comp (hf.dist hg))
  simp only [Function.comp_apply,h,dist_self,Complex.ofReal_zero,avg_zero,
    integral_complex_ofReal,Complex.ofReal_eq_zero] at he
  have hi := (hf.dist hg).integrable_of_hasCompactSupport (μ := σ)
    (HasCompactSupport.of_compactSpace _)
  have hz := (integral_eq_zero_iff_of_nonneg (fun _ => dist_nonneg) hi).mp he
  filter_upwards [hz] with θ hθ
  exact dist_eq_zero.mp hθ

/-- There is a single projected global for a mask, independent of the
frozen word. This assertion holds simultaneously for every such word. -/
theorem Dist.conditional_faces (hσ : Dist hu hc ρ u σ)
    (co : ∀ i j, Commute (U i) (U j)) (e : Mask m n) (z : Fin n → Slots ι) :
    ∀ᵐ θ : Label ι K n ∂σ, ∀ w : Fin n → Slots ι, (θ : Measure (Cube ι K n)).map (e.restrict w) =
      (e.project z θ : Measure (Cube ι K m)) := by
  apply ae_all_iff.mpr
  intro w
  have he := hσ.on_atoms (e.project_cont w) (e.project_cont z)
    (fun a => by rw [e.project_atom co,e.project_atom co])
  exact he.mono fun _ h => congrArg ProbabilityMeasure.toMeasure h

omit [Fintype ι] [MeasurableSpace X] in
theorem generator_commutes (co : ∀ i j, Commute (U i) (U j)) (i : ι) (k : ℤ) (g : group U) :
    Commute g.val (U i ^ k) := by
  apply Commute.zpow_right
  obtain ⟨g,hg⟩ := g
  change Commute g (U i)
  change g ∈ Subgroup.closure (Set.range U) at hg
  induction hg using Subgroup.closure_induction_left with
  | one => exact Commute.one_left _
  | mul_left x hx y _ ih =>
    obtain ⟨j,rfl⟩ := hx
    exact (co j i).mul_left ih
  | inv_mul_cancel x hx y _ ih =>
    obtain ⟨j,rfl⟩ := hx
    exact (co j i).inv_left.mul_left ih

def diagonal (T : K → K) (y : Cube ι K n) : Cube ι K n := fun w => T (y w)

omit [Fintype ι] [MeasurableSpace K] [BorelSpace K] [MetrizableSpace K] [CompactSpace K]
    [SecondCountableTopology K] in
theorem diagonal_cont {T : K → K} (ht : Continuous T) :
    Continuous (diagonal (ι := ι) (n := n) T) :=
  continuous_pi fun _ => ht.comp (continuous_apply _)

/-- Shift equivariance of the coding is enough. E.g. use the original
observation shift model with the identity enc_shift. -/
theorem Dist.invariant (hσ : Dist hu hc ρ u σ)
    (co : ∀ i j, Commute (U i) (U j)) (i : ι) (k : ℤ) (T : K → K) (ht : Continuous T)
    (eq : ∀ x, code ((U i ^ k) x) = T (code x)) :
    MeasurePreserving (Prod.map id (diagonal T)) (initial σ) (initial σ) := by
  have hd := diagonal_cont (ι := ι) (n := n) ht
  refine transport hσ.1 hσ.1 (MeasurePreserving.id _) hd.measurable ?_
  have hc' := ProbabilityMeasure.continuous_map hd
  have h : ∀ a : Fin n → PairTimes ι,
      (atom hu hc a).map hd.measurable.aemeasurable = id (atom hu hc a) := by
    intro a
    apply ProbabilityMeasure.toMeasure_injective
    change (μ.map (cube U code a)).map (diagonal T) = μ.map (cube U code a)
    rw [Measure.map_map hd.measurable (cube_meas hu hc a)]
    have he : diagonal T ∘ cube U code a = cube U code a ∘ (U i ^ k) := by
      funext x w
      let g := (List.ofFn (fun r => move U (a r) (w r))).prod
      change T (code (g.val x)) = code (g.val ((U i ^ k) x))
      rw [← eq,← Equiv.Perm.mul_apply,← Equiv.Perm.mul_apply,(generator_commutes co i k g).eq]
    rw [he,← Measure.map_map (cube_meas hu hc a) (hu i k).measurable,(hu i k).map_eq]
  exact (hσ.on_atoms hc' continuous_id h).mono fun _ hθ => congrArg ProbabilityMeasure.toMeasure hθ

/-- An arbitrary frozen face has its correct integrated law even if a
different word is used to define the projected global. -/
theorem Dist.fixed_face (hσ : Dist hu hc ρ u σ) (hτ : Dist hu hc ρ u τ)
    (hl : ∀ k, Law (ρ k)) (co : ∀ i j, Commute (U i) (U j))
    (e : Mask m n) (z w : Fin n → Slots ι) :
    MeasurePreserving (Prod.map (e.project z) (e.restrict w)) (initial σ) (initial τ) :=
  transport hσ.1 hτ.1 (hσ.face_label hτ hl co e z)
    (e.restrict_cont w).measurable ((hσ.conditional_faces co e z).mono fun _ h => h w)

end Dynamics.JointRotation.Join.Ordered
