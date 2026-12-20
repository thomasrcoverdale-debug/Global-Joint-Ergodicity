import Dynamics.JoinSaturate
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-! From generation of the inverse-limit sigma algebra by the level maps
to actual L² density. The proof first handles indicators and then uses
Lp induction and compatibility of addition on nested stages. -/

open MeasureTheory Filter Topology
open scoped Classical ENNReal
noncomputable section
namespace Dynamics.JointRotation.Join.Saturation

variable {A : ℕ → Level} {B : Level}

theorem countable_tests (b : Level) [MeasurableSpace.CountablyGenerated b.X] :
    ∃ t : ℕ → Space b, DenseRange t := by
  letI : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  exact TopologicalSpace.exists_dense_seq (Space b)

def cylinders (leg : ∀ n, Link (A n) B) : Set (Set B.X) :=
  {s | ∃ (n : ℕ) (t : Set (A n).X), MeasurableSet t ∧ (leg n).map ⁻¹' t = s}

theorem Link.compose {a b c : Level} (e : Link a b) (f : Link b c)
    {g : Link a c} (h : ∀ x, e.map (f.map x) = g.map x) (x : Space a) :
    f.pull (e.pull x) = g.pull x := by
  apply Lp.ext
  refine (f.coe _).trans ((f.preserve.quasiMeasurePreserving.ae_eq (e.coe x)).trans ?_)
  refine EventuallyEq.trans ?_ (g.coe x).symm
  exact ae_of_all _ fun y => congrArg x (h y)

variable (e : ∀ n, Link (A n) (A (n+1))) (leg : ∀ n, Link (A n) B)
  (comm : ∀ n x, (e n).map ((leg (n+1)).map x) = (leg n).map x)

include comm in
theorem cylinder_algebra : IsSetAlgebra (cylinders leg) := by
  let R (n : ℕ) := {s : Set B.X |
    ∃ t : Set (A n).X, MeasurableSet t ∧ (leg n).map ⁻¹' t = s}
  have up : Monotone R := by
    apply monotone_nat_of_le_succ
    rintro n _ ⟨t,ht,rfl⟩
    refine ⟨(e n).map ⁻¹' t,(e n).preserve.measurable ht,?_⟩
    ext x
    simp only [Set.mem_preimage,comm]
  refine ⟨⟨0,∅,MeasurableSet.empty,rfl⟩,?_,?_⟩
  · rintro _ ⟨n,t,ht,rfl⟩
    exact ⟨n,tᶜ,ht.compl,rfl⟩
  · rintro s t ⟨n,hs⟩ ⟨m,ht⟩
    obtain ⟨v,hv,rfl⟩ := up (le_max_left n m) (show s ∈ R n from hs)
    obtain ⟨w,hw,rfl⟩ := up (le_max_right n m) (show t ∈ R m from ht)
    exact ⟨max n m,v ∪ w,hv.union hw,rfl⟩

include comm in
theorem dense_cylinders (gen : B.m = MeasurableSpace.generateFrom (cylinders leg)) :
    Dense {x : Space B | ∃ n y, (leg n).pull y = x} := by
  let R (n : ℕ) := Set.range (leg n).pull
  let S := {x : Space B | ∃ n y, (leg n).pull y = x}
  have up : Monotone R := by
    apply monotone_nat_of_le_succ
    rintro n _ ⟨x,rfl⟩
    exact ⟨(e n).pull x,Link.compose (e n) (leg (n+1)) (comm n) x⟩
  have add : ∀ x ∈ S, ∀ y ∈ S, x+y ∈ S := by
    rintro x ⟨n,hx⟩ y ⟨m,hy⟩
    obtain ⟨v,rfl⟩ := up (le_max_left n m) (show x ∈ R n from hx)
    obtain ⟨w,rfl⟩ := up (le_max_right n m) (show y ∈ R m from hy)
    exact ⟨max n m,v+w,map_add _ _ _⟩
  have md := Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite B.μ
    (cylinder_algebra e leg comm) gen
  intro z
  refine Lp.induction (p := 2) (μ := B.μ) (E := ℂ) (by norm_num)
    (fun x => x ∈ closure S) ?_ ?_ isClosed_closure z
  · intro c s hs hμs
    change indicatorConstLp 2 hs hμs.ne c ∈ closure S
    letI : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
    apply closure_mono _ (md.indicatorConstLp_subset_closure 2 c ⟨s,hs,hμs.ne,rfl⟩)
    rintro _ ⟨_,⟨n,t,ht,rfl⟩,_,rfl⟩
    refine ⟨n,indicatorConstLp 2 ht (measure_ne_top _ _) c,?_⟩
    apply Lp.ext
    refine ((leg n).coe _).trans
      (((leg n).preserve.quasiMeasurePreserving.ae_eq indicatorConstLp_coeFn).trans ?_)
    refine EventuallyEq.trans ?_ indicatorConstLp_coeFn.symm
    exact ae_of_all _ fun x => by simp [Set.indicator,Function.comp_def]
  · intro _ _ _ _ _ hf hg
    exact map_mem_closure₂ (f := (· + ·)) continuous_add hf hg add

end Dynamics.JointRotation.Join.Saturation
