import Dynamics.EightAE
import Dynamics.EightSeqLp

/-! # The sequence questions with inverse and commutation laws modulo null sets

All inputs are genuine L∞ classes. One conull set witnesses that the
convergent L² sequence represents the requested averages at every N.
The necessity argument only needs a strict single-map system on a
standard Borel space.
-/
open Filter MeasureTheory Topology Finset
open scoped Classical ENNReal
noncomputable section
namespace Dynamics.JointRotation.Sequences
open Diagonal Convergence
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 2000

variable {ι X : Type} [Fintype ι] (a : ι → ℕ → ℤ)
    [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T S : ι → X → X} {P : ι → Equiv.Perm X}

def AENormLimit (μ : Measure X) [IsProbabilityMeasure μ] (T S : ι → X → X)
    (F : ι → Lp ℂ ∞ μ) : Prop :=
  ∃ v : ℕ → Lp ℂ 2 μ,
    (∀ᵐ x ∂μ, ∀ N : ℕ, v N x =
      (∑ n ∈ range N, ∏ i, F i (signed (T i) (S i) (a i (n+1)) x)) / (N : ℂ)) ∧
    Tendsto v atTop (𝓝 (ConstantMean F))

theorem ae_limit_iff (hu : ∀ i, Pres μ (P i))
    (e : ∀ᵐ x ∂μ, ∀ i z, signed (T i) (S i) z x = (P i ^ z) x)
    (F : ι → Lp ℂ ∞ μ) :
    AENormLimit a μ T S F ↔ ClassLimit a hu F := by
  let v (N : ℕ) := (N : ℂ)⁻¹ • ∑ n ∈ range N, rowClass a hu F n
  have hv : ∀ᵐ x ∂μ, ∀ N : ℕ, v N x =
      (∑ n ∈ range N, ∏ i, F i (signed (T i) (S i) (a i (n+1)) x)) / (N : ℂ) := by
    apply ae_all_iff.mpr
    intro N
    filter_upwards [e,class_mean_ae a hu F N] with x hx he
    simp_rw [hx]
    exact he
  refine ⟨?_,fun h => ⟨v,hv,h⟩⟩
  rintro ⟨w,hw,lim⟩
  have eq : w = v := by
    funext N
    apply Lp.ext
    filter_upwards [hw,hv] with x hx hy
    exact (hx N).trans (hy N).symm
  rw [eq] at lim
  exact lim

def AECommuting : Prop :=
  ∀ {Y : Type} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    (T S : ι → Y → Y), AEFam ν T S →
    ∀ F : ι → Lp ℂ ∞ ν, AENormLimit a ν T S F

def AESingle : Prop :=
  ∀ {Y : Type} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    (T S : Y → Y), Ergodic T ν → Measurable S →
    (∀ᵐ x ∂ν, S (T x) = x) → (∀ᵐ x ∂ν, T (S x) = x) →
    ∀ F : ι → Lp ℂ ∞ ν, AENormLimit a ν (fun _ => T) (fun _ => S) F

theorem AllPhases.aeCommuting {a : ι → ℕ → ℤ} (h : AllPhases a) :
    AECommuting a := by
  intro Y _ ν _ T S hs F
  obtain ⟨P,he,hi,hc,e⟩ := hs.strictify
  have hu : ∀ i, Pres ν (P i) := fun i => Pres.of_ergodic (he i) (hi i)
  apply (ae_limit_iff a hu e F).mpr
  exact (all_classes a hu).mpr
    ((kuca_problem_one a).mpr ((allPhases_iff a).mp h) ν P he hi hc) F

theorem AECommuting.single {a : ι → ℕ → ℤ} (h : AECommuting a) : AESingle a := by
  intro Y _ ν _ T S he hi hl hr F
  exact h ν (fun _ => T) (fun _ => S)
    ⟨fun _ => he,fun _ => hi,fun _ => hl,fun _ => hr,fun _ _ => ae_of_all _ fun _ => rfl⟩ F

theorem AESingle.standard {a : ι → ℕ → ℤ} (h : AESingle a) : StandardSingleMap a := by
  intro Y _ _ ν _ V he hi
  have hu : ∀ _ : ι, Pres ν V := fun _ => Pres.of_ergodic he hi
  apply (all_classes a (U := fun _ => V) hu).mp
  intro F
  have hl : ∀ᵐ x ∂ν, V⁻¹ (V x) = x := ae_of_all _ (Equiv.symm_apply_apply V)
  have hr : ∀ᵐ x ∂ν, V (V⁻¹ x) = x := ae_of_all _ (Equiv.apply_symm_apply V)
  have e : ∀ᵐ x ∂ν, ∀ _ : ι, ∀ z : ℤ, signed V ⇑V⁻¹ z x = (V ^ z) x :=
    ae_of_all _ fun x _ z => congrFun (signed_perm V z) x
  exact (ae_limit_iff a (P := fun _ => V) (T := fun _ => V) (S := fun _ => ⇑V⁻¹) hu e F).mp
    (h ν V ⇑V⁻¹ he hi hl hr F)

theorem kuca_ae : AECommuting a ↔ AllPhases a :=
  ⟨fun h => (allPhases_iff a).mpr ((single_standard a).mp (AESingle.standard (AECommuting.single h))),
    AllPhases.aeCommuting⟩

theorem frantzikinakis_ae : AllPhases a → AESingle a := fun h =>
  AECommuting.single (AllPhases.aeCommuting h)

theorem single_ae_iff : AESingle a ↔ AllPhases a :=
  ⟨fun h => (allPhases_iff a).mpr ((single_standard a).mp h.standard),
    frantzikinakis_ae a⟩

end Dynamics.JointRotation.Sequences
