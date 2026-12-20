import Dynamics.SevenPinLaw

/-! # The required name translations follow from the selected shifts

Generate the action on parameters by the retained permutations themselves.
Each group element needs one witness on names. No compatibility between
different word representatives of the same group element is required. -/
open MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Single
open Dynamics.Joint.Strip.Labels Saturation.Inverse.Ordered
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 1100

namespace Independent
variable {J U : Type} [MeasurableSpace U] {μ : Measure U} (D : Setting J U)
    (shift : ∀ᵐ u ∂μ, ∀ j n, Carries (D.name u) (D.name (D.T j n u)) (D.S j n))
    (T : J → Equiv.Perm U) (pres : ∀ j, JointRotation.Pres μ (T j))
    (ident : ∀ j n, D.T j n = ⇑((T j)^n))

include shift pres ident in
theorem on_group (g : group T) :
    MeasurePreserving ⇑g.val μ μ ∧
      ∃ p : D.Q, ∀ᵐ u ∂μ, Carries (D.name u) (D.name (g.val u)) p := by
  let P := fun a : Equiv.Perm U => MeasurePreserving ⇑a μ μ ∧
      ∃ p : D.Q, ∀ᵐ u ∂μ, Carries (D.name u) (D.name (a u)) p
  have step (j : J) (n : ℤ) (a : Equiv.Perm U) (ha : P a) : P ((T j)^n * a) := by
    obtain ⟨mp,p,hp⟩ := ha
    refine ⟨(pres j n).comp mp,D.S j n + p,?_⟩
    filter_upwards [hp,mp.quasiMeasurePreserving.ae shift] with u hu h
    have e := h j n
    rw [ident] at e
    exact hu.compose e
  obtain ⟨a,ha⟩ := g
  change a ∈ Subgroup.closure (Set.range T) at ha
  change P a
  induction ha using Subgroup.closure_induction_left with
  | one =>
    refine ⟨MeasurePreserving.id μ,0,ae_of_all μ fun u => ?_⟩
    exact ⟨AddEquiv.refl _,fun l => (zero_vadd _ _).symm⟩
  | mul_left x hx y _ ih =>
    obtain ⟨j,rfl⟩ := hx
    simpa only [zpow_one] using step j 1 y ih
  | inv_mul_cancel x hx y _ ih =>
    obtain ⟨j,rfl⟩ := hx
    simpa only [zpow_neg_one] using step j (-1) y ih

variable [hJ : Fintype J]

def additive (co : ∀ i j, Commute (T i) (T j)) : AddCommGroup (Additive (group T)) where
  __ := inferInstanceAs (AddGroup (Additive (group T)))
  add_comm g h := congrArg Additive.ofMul (Subtype.ext (group_comm co g.toMul h.toMul))

def action : AddAction (Additive (group T)) U where
  vadd g u := g.toMul.val u
  zero_vadd _ := rfl
  add_vadd _ _ _ := rfl

include hJ shift pres ident in
theorem of_shift [SecondCountableTopology D.H] 
    {Ω V Z : Type} [MeasurableSpace Ω] [MeasurableSpace V] [MeasurableSpace Z]
    [StandardBorelSpace Ω] [StandardBorelSpace V]
    {ρ : Measure Ω} [IsProbabilityMeasure ρ] {ν : Measure V} {β : Measure Z} [SFinite β]
    (co : ∀ i j, Commute (T i) (T j))
      (coord : ∀ᵐ u ∂μ, ∃ h : D.H → ℝ, Continuous h ∧ (∀ a, 0 < h (D.name u a)) ∧
        Summable (fun a => (h (D.name u a)) ^ 2))
      (x : Ω → U) (y : Ω → V) (mx : Measurable x) (my : Measurable y)
      (xy : ρ.map (fun ω => (y ω,x ω)) = ν.prod μ)
      (b : Ω → Z) (mb : Measurable b)
      (xb : ρ.map (fun ω => (x ω,b ω)) = μ.prod β)
      {L : V → Type} [∀ v, AddCommGroup (L v)] (w : ∀ v, L v → D.H) (p : Ω → D.Q)
      (mp : ∀ (c : D.H) (q : D.Q), Measurable (fun ω => dist (p ω +ᵥ c) (q +ᵥ c)))
      {E : Set Z} (mE : MeasurableSet E) (pE : 0 < β E)
      (carr : ∀ᵐ ω ∂ρ, b ω ∈ E → Carries (D.name (x ω)) (w (y ω)) (p ω))
      (a : ∀ u, ℕ → D.I u) (sur : ∀ u, Function.Surjective (a u))
      (near : ∀ j c, Measurable (fun u => dist (D.b j u) c))
      (meas : ∀ j n, Measurable (fun u => dist (D.name u (a u n)) (D.b j u))) :
    Independent μ D := by
  letI : Countable (Additive (group T)) := inferInstanceAs (Countable (group T))
  letI : AddCommGroup (Additive (group T)) := additive T co
  letI : AddAction (Additive (group T)) U := action T
  letI : MeasurableSpace (Additive (group T)) := ⊤
  have mpT (g : Additive (group T)) : MeasurePreserving (g +ᵥ ·) μ μ :=
    (on_group D shift T pres ident g.toMul).1
  letI : MeasurableConstVAdd (Additive (group T)) U :=
    ⟨fun g => (mpT g).measurable⟩
  letI : MeasurableVAdd (Additive (group T)) U := ⟨fun _ _ _ => trivial⟩
  letI : VAddInvariantMeasure (Additive (group T)) U μ :=
    ⟨fun g _ hs => (mpT g).measure_preimage hs.nullMeasurableSet⟩
  choose B hB using fun g : Additive (group T) => (on_group D shift T pres ident g.toMul).2
  refine Independent.mk B hB T pres ident ?_ ?_ coord x y mx my xy b mb xb
    w p mp mE pE carr a sur near meas
  · intro j n
    refine ⟨Additive.ofMul (generator T j ^ n),?_⟩
    rw [ident]
    change _ = ⇑((generator T j ^ n).val)
    rw [Subgroup.coe_zpow]
    rfl
  · intro j n g u
    rw [ident]
    have h := group_comm co (generator T j ^ n) g.toMul
    rw [Subgroup.coe_zpow] at h
    exact DFunLike.congr_fun h.eq u

end Independent
end Dynamics.JointRotation.Join.Single
