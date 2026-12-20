import Dynamics.SixthDiagonalCodes

/-! # A genuine action on an arbitrary existing factor code

Measurable representatives of individual induced transformations may
fail to compose on an exceptional set. The simultaneous domain of the
action laws is invariant under them by associativity. On its complement
give every group element the identity action. This retains the given
code, its conditional laws, and all previously selected names. -/
open MeasureTheory Filter
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Orbit

variable {Γ Y : Type} [Group Γ] [Countable Γ] {H : MeasurableSpace Y} [m : MeasurableSpace Y]
  {μ : Measure Y} {d : Y → ℕ → Bool}

theorem realize (hd : FactorCode μ H d) (T : Γ → Y → Y)
    (one : ∀ y, T 1 y = y) (mul : ∀ g h y, T (g*h) y = T g (T h y))
    (pres : ∀ g, MeasurePreserving (T g) μ μ) (field : ∀ g, Measurable[H,H] (T g)) :
    ∃ P : Γ →* Equiv.Perm (ℕ → Bool), (∀ g, Measurable ⇑(P g)) ∧
      ∀ᵐ y ∂μ, ∀ g, d (T g y) = P g (d y) := by
  choose F mf eq using fun g => hd.read_code (hd.measurable.comp (field g))
  let S : Set (ℕ → Bool) := {t | F 1 t = t ∧ ∀ g h, F (g*h) t = F g (F h t)}
  have me {f g : (ℕ → Bool) → ℕ → Bool} (hf : Measurable f) (hg : Measurable g) :
      MeasurableSet {t | f t = g t} := by
    simp only [funext_iff,Set.setOf_forall]
    exact MeasurableSet.iInter fun n => measurableSet_eq_fun_of_countable
      ((measurable_pi_apply n).comp hf) ((measurable_pi_apply n).comp hg)
  have ms : MeasurableSet S := by
    simp only [S,Set.setOf_and,Set.setOf_forall]
    exact (me (mf 1) measurable_id).inter
      (MeasurableSet.iInter fun g => MeasurableSet.iInter fun h =>
        me (mf (g*h)) ((mf g).comp (mf h)))
  have stable (t) (ht : t ∈ S) (k : Γ) : F k t ∈ S := by
    constructor
    · rw [← ht.2,one_mul]
    · intro g h
      rw [← ht.2,← ht.2 h k,← ht.2,mul_assoc]
  let W (g : Γ) := S.piecewise (F g) id
  have h1 (t) : W 1 t = t := by
    by_cases ht : t ∈ S
    · exact (Set.piecewise_eq_of_mem _ _ _ ht).trans ht.1
    · simp [W,ht]
  have hm (g h : Γ) (t) : W (g*h) t = W g (W h t) := by
    by_cases ht : t ∈ S
    · simp only [W,Set.piecewise_eq_of_mem _ _ _ ht,
        Set.piecewise_eq_of_mem _ _ _ (stable t ht h)]
      exact ht.2 g h
    · simp [W,ht]
  let V (g : Γ) : Equiv.Perm (ℕ → Bool) :=
    { toFun := W g
      invFun := W g⁻¹
      left_inv := fun t => by rw [← hm,inv_mul_cancel,h1]
      right_inv := fun t => by rw [← hm,mul_inv_cancel,h1] }
  let P : Γ →* Equiv.Perm (ℕ → Bool) :=
    { toFun := V
      map_one' := Equiv.ext h1
      map_mul' := fun g h => Equiv.ext (hm g h) }
  refine ⟨P,fun g => (mf g).piecewise ms measurable_id,?_⟩
  have all := ae_all_iff.mpr eq
  have later (g : Γ) := (pres g).quasiMeasurePreserving.ae all
  filter_upwards [all,ae_all_iff.mpr later] with y hy hz g
  have good : d y ∈ S := by
    constructor
    · simpa only [Function.comp_apply,one] using (hy 1).symm
    · intro a b
      exact (hy (a*b)).symm.trans ((congrArg d (mul a b y)).trans
        ((hz b a).trans (congrArg (F a) (hy b))))
  change d (T g y) = W g (d y)
  rw [show W g (d y) = F g (d y) from Set.piecewise_eq_of_mem _ _ _ good]
  exact hy g

end Dynamics.JointRotation.Join.Orbit
