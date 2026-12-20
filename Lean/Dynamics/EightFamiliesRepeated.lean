import Dynamics.EightFamiliesApplications
import Dynamics.EightSeqSquareWeighted
import Dynamics.EightIndividual

/-! # Applications on arbitrary repeated invertible maps

Ergodic decomposition over the invariant field supplies the ordinary
limit on the space and on its Cartesian square. This also handles
continuous variation of fiber eigenvalues, without choosing a measurable
family of eigenfunctions. All applications retain the scalar hypotheses. -/
open MeasureTheory MeasurableSpace Filter Topology Finset
open scoped ComplexConjugate Classical
noncomputable section
namespace Dynamics.JointRotation.Sequences
open Diagonal Convergence
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 1600
variable {X : Type} {m : MeasurableSpace X} {m₂ : MeasurableSpace (X × X)} [m₀ : MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T : Equiv.Perm X} {g : X → ℂ}

theorem individual_zero (ht : Pres μ T) (hg : BM g) (h : OffKronecker μ T g) :
    μ[g|individualField μ T] =ᵐ[μ] 0 := by
  obtain ⟨c,f,hc,mf,bf,e⟩ := normalize_bm hg
  rw [e] at h ⊢
  have hf : OffKronecker μ T f := by
    intro z v hv
    have eq : (∫ x, v x * conj ((c • f) x) ∂μ) =
        conj c * (∫ x, v x * conj (f x) ∂μ) := by
      rw [← integral_const_mul]
      simp only [Pi.smul_apply,smul_eq_mul,map_mul,mul_left_comm]
    exact (mul_eq_zero.mp (eq.symm.trans (h z v hv))).resolve_left (by simpa using hc)
  refine (condExp_smul c f (individualField μ T)).trans ?_
  filter_upwards [off_individual ht mf bf hf] with x hx
  simp [hx]

variable {ι : Type} [Fintype ι] {a : ι → ℕ → ℤ} {f : ι → X → ℂ}
    {U : ι → Equiv.Perm X}

theorem zeroU2_of_reduction (hu : ∀ i, Pres μ (U i)) (hf : ∀ i, BM (f i))
    (h : Weighted a μ U f (fun i => μ[f i|individualField μ (U i)]))
    (i : ι) (hz : ZeroU2 μ (U i) (f i)) : Vanishes a μ U f := by
  have mem : MemLp (f i) 2 μ := by
    obtain ⟨mf,C,_,bf⟩ := hf i
    exact MemLp.of_bound mf.aestronglyMeasurable C (ae_of_all μ bf)
  exact h.vanishes i (hu i) (individual_zero (hu i) (hf i)
    ((hz.correlation (hu i) (hf i).essential).off (hu i) mem))

/-- Order-one control in the ergodic single-map question permits any zero-mean slot. -/
theorem any_mean_zero (h : Fourier a) (he : Ergodic T μ) (hi : Measurable ⇑T⁻¹)
    (hf : ∀ i, EssentialTest μ (f i)) (i : ι) (hz : (∫ x, f i x ∂μ) = 0) :
    Tendsto (fun n => element μ (plain a (fun _ => T) f n)) atTop (𝓝 0) := by
  have lim := frantzikinakis_problem_one a h μ T he hi f hf
  unfold NormLimit at lim
  have eq : (fun _ : X => ∏ j, ∫ x, f j x ∂μ) =ᵐ[μ] 0 :=
    ae_of_all μ fun _ => prod_eq_zero (mem_univ i) hz
  rw [Square.element_null eq] at lim
  exact lim

variable [StandardBorelSpace X]

/-- Equality of the literal invariant sigma fields suffices for (13). -/
theorem common_invariants (h : Fourier a) (hu : ∀ i, Pres μ (U i))
    (co : ∀ i j, Commute (U i) (U j)) (hf : ∀ i, BM (f i))
    (hm : m ≤ m₀) (eq : ∀ i, m = invariants (U i)) :
    InvariantLimit a μ U f := by
  have mp (i) : MeasurePreserving (U i) μ μ := by simpa using hu i 1
  have hi (i) : Measurable ⇑(U i)⁻¹ := by simpa using (hu i (-1)).measurable
  refine component_limit h hm (fun i => (eq i).le) (ae_all_iff.mpr ?_)
    (fun i => (mp i).measurable) hi co hf
  intro i
  rw [eq i]
  exact Decomposition.ergodic (mp i)

/-- Uniform weighted replacement needs only the corresponding common-field
condition on the square in this argument. -/
theorem common_square (h : Fourier a) (hu : ∀ i, Pres μ (U i))
    (co : ∀ i j, Commute (U i) (U j)) (hf : ∀ i, BM (f i))
    (hm : m₂ ≤ m₀.prod m₀) (eq : ∀ i, m₂ = @invariants (X × X) (m₀.prod m₀) ((U i).prodCongr (U i))) :
    Weighted a μ U f (fun i => μ[f i|individualField μ (U i)]) ∧
    (∀ i, ZeroU2 μ (U i) (f i) → Vanishes a μ U f) := by
  letI : MeasurableSpace (X × X) := m₀.prod m₀
  have co' (i j) : Commute ((U i).prodCongr (U i) : Equiv.Perm (X × X))
      ((U j).prodCongr (U j)) := by
    have e : U i * U j = U j * U i := co i j
    exact congrArg (fun T : Equiv.Perm X => (T.prodCongr T : Equiv.Perm _)) e
  have w := squareWeighted (a := a) hu (fun _ hF => common_invariants h
    (fun i => Square.pres (hu i)) co' hF hm eq) f hf
  exact ⟨w,zeroU2_of_reduction hu hf w⟩

theorem single_invariant (h : Fourier a) (ht : Pres μ T) (hf : ∀ i, BM (f i)) :
    InvariantLimit a μ (fun _ => T) f := by
  have hp : MeasurePreserving T μ μ := by simpa using ht 1
  have hi : Measurable ⇑T⁻¹ := by simpa using (ht (-1)).measurable
  exact repeated_limit h hp hi (Decomposition.ergodic hp) hf

theorem repeated (h : Fourier a) (ht : Pres μ T) (hf : ∀ i, BM (f i)) :
    InvariantLimit a μ (fun _ => T) f ∧
    Weighted a μ (fun _ => T) f (fun i => μ[f i|individualField μ T]) ∧
    (∀ i, ZeroU2 μ T (f i) → Vanishes a μ (fun _ => T) f) := by
  have w := squareWeighted (a := a) (U := fun _ => T) (fun _ => ht)
    (fun _ hF => single_invariant h (Square.pres ht) hF) f hf
  exact ⟨single_invariant h ht hf,w,zeroU2_of_reduction (fun _ => ht) hf w⟩

theorem three_families_repeated {s : ℕ} {a : Fin s → ℕ → ℤ} {f : Fin s → X → ℂ}
    (h : FamilyRotationTests) (ha : Family a) (ht : Pres μ T) (hf : ∀ i, BM (f i)) :
    InvariantLimit a μ (fun _ => T) f ∧
    Weighted a μ (fun _ => T) f (fun i => μ[f i|individualField μ T]) ∧
    (∀ i, ZeroU2 μ T (f i) → Vanishes a μ (fun _ => T) f) :=
  repeated (cyclic_necessary (h s a ha)) ht hf

end Dynamics.JointRotation.Sequences
