import Dynamics.FifthMeanObserve

/-! # Suffix regressions in the admissible saturation class

The collection of conditional expectations with observations on a
family of faces is closed under prefix lifts. This makes each regression
a prescribed identity of the single saturated object used for the rolls.
-/
open MeasureTheory Filter Topology TopologicalSpace ProbabilityTheory
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Ordered
open Dynamics.JointRotation.Join.Ordered
open Dynamics.JointRotation.Join.Ordered.Regression
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 1024
variable {ι X K α : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}
  [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K] [CompactSpace K]
  [MetrizableSpace K] [SecondCountableTopology K] {code : X → K}
  {u : Ultrafilter ℕ} {s : Finset (Slots ι)} {n k m : ℕ}
attribute [local instance high] labelMeas labelBorel labelCompact labelMetric

namespace Data
variable (A : Data μ U ρ code u s)

private theorem prefix_aux (f : α → Cut (Slots ι) n k) (g : α → Cut (Slots ι) m (k+1))
    (q : Slots ι → Cut (Slots ι) m n) (he : m = 1+n)
    (hq : ∀ c w, HEq ((q c).insert w) (cat (fun _ : Fin 1 => c) n w))
    (hg : ∀ a c w, (g a).insert ((Cut.first k c).insert w) = (q c).insert ((f a).insert w))
    (c : Slots ι) {F : State ι K n → ℝ} (hF : Integrable F (initial (A.σ n))) :
    (initial (A.σ m))[F ∘ A.face (q c) 1 | (A.inspect g).read A.raw] =ᵐ[initial (A.σ m)]
      ((initial (A.σ n))[F | (A.inspect f).read A.raw]) ∘ A.face (q c) 1 := by
  subst m
  let z := cat (fun _ : Fin 1 => c) n (fun _ => c)
  have he : select (K := K) (q c) = (Mask.suffix 1 n).restrict z := by
    funext y w
    simp only [select,Function.comp_apply, Mask.restrict,suffix_insert,z,prefix_cat]
    exact congrArg y (eq_of_heq (hq c w))
  have hp : project (K := K) (q c) = (Mask.suffix 1 n).project z := by
    funext θ
    apply ProbabilityMeasure.toMeasure_injective
    change θ.toMeasure.map (select (q c)) = θ.toMeasure.map ((Mask.suffix 1 n).restrict z)
    rw [he]
  have eq := A.face_eq (q c)
  rw [he,hp] at eq
  change A.face (q c) 1 =ᵐ[initial (A.σ (1+n))] Regression.row (m := 1) z at eq
  rw [A.inspect_read f, A.inspect_prefix f g (fun a j w =>
    (hg a j w).trans (eq_of_heq (hq j _)))]
  exact (condExp_congr_ae (eq.fun_comp F)).trans
    ((A.suffix_real z (positions f) hF).trans (eq.symm.fun_comp _))

theorem suffix_prefix_step (f : α → Cut (Slots ι) n k)
    (c : Slots ι) {F : State ι K n → ℝ} (hF : Integrable F (initial (A.σ n))) :
    (initial (A.σ (n+1)))[F ∘ A.face (Cut.first n c) 1 |
      (A.inspect fun a => (f a).lift).read A.raw] =ᵐ[initial (A.σ (n+1))]
      ((initial (A.σ n))[F | (A.inspect f).read A.raw]) ∘ A.face (Cut.first n c) 1 :=
  A.prefix_aux f _ (Cut.first n) (Nat.add_comm n 1) (Cut.first_cat n)
    (fun a => Cut.lift_first (f a)) c hF

def suffixTests : A.ground.Tests := fun {i} H F G =>
  (∃ (β : Type) (k : ℕ) (f : β → Cut (Slots ι) i k), H = A.inspect f) ∧
    Integrable F (initial (A.σ i)) ∧
    (initial (A.σ i))[F | H.read A.raw] =ᵐ[initial (A.σ i)] G

theorem suffix_valid : A.Valid A.suffixTests := by
  intro i H F G h
  have hh : A.suffixTests H F G := by
    induction h with
    | base _ _ _ h => exact h
    | @step i H F G _ R c ih =>
      obtain ⟨⟨β,k,f,rfl⟩,hi,hg⟩ := ih
      have mp := A.preserve (Cut.first i c) 1
      exact ⟨⟨β,k+1,fun a => (f a).lift,rfl⟩,
        (mp.integrable_comp hi.aestronglyMeasurable).mpr hi,
        (A.suffix_prefix_step f c hi).trans (mp.quasiMeasurePreserving.ae_eq hg)⟩
  exact fun _ => hh.2.2

theorem suffix_fixed (J : Set (Fin n → Slots ι)) {F : State ι K n → ℝ}
    (hF : Integrable F (initial (A.σ n))) :
    A.layout.fixed (A.layout.observed n J) F
      ((initial (A.σ n))[F | MeasurableSpace.comap (observedRow (K := K) J) inferInstance]) := by
  let f := fun w : J => Cut.vertex n w.val
  have hp : positions f = J := by
    ext v
    constructor
    · rintro ⟨a,w,rfl⟩
      rw [show f a = Cut.vertex n a.val from rfl,Cut.vertex_insert]
      exact a.property
    · intro h
      exact ⟨⟨v,h⟩,Fin.elim0,Cut.vertex_insert _ _⟩
  apply A.valid_mem A.suffix_valid
  refine ⟨⟨J,0,f,rfl⟩,hF,?_⟩
  have eq := A.inspect_read f
  rw [hp] at eq
  exact (congrArg (fun M => (initial (A.σ n))[F | M]) eq).eventuallyEq

/-- The actual extension carries the same kernel for every integrable
real-valued test, including tests depending on the original global. -/
theorem suffix_extension (B : Obj A.layout)
    (J : Set (Fin n → Slots ι)) {F : State ι K n → ℝ}
    (hF : Integrable F (initial (A.σ n))) :
    (B.val.base.L n).μ[F ∘ B.val.base.observe n | (A.layout.observed n J).read B.val] =ᵐ[
      (B.val.base.L n).μ]
      ((initial (A.σ n))[F | MeasurableSpace.comap (observedRow (K := K) J) inferInstance])
        ∘ B.val.base.observe n :=
  B.property.regression _ _ _ (A.suffix_fixed J hF) hF

end Data
end Dynamics.JointRotation.Join.Saturation.Inverse.Ordered
