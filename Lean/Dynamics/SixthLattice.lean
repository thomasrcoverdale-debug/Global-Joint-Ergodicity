import Dynamics.FourthTransport
import Dynamics.LiftTheoremTest

/-! # Explicit residue form of the lattice obstruction for arbitrary layout laws -/
noncomputable section
open MeasureTheory Filter Topology Finset
open scoped Classical
namespace Dynamics.Joint.Strip
open Dynamics.JointRotation
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 1024

/-- Density of the strip forces integral independence of the frequencies
modulo one, including when the frequency index type is empty. -/
theorem strip_nonresonant {I : Type} [Fintype I] {θ : I → ℝ}
    (h : DenseRange (stripMap θ)) : Labels.Param.Nonresonant θ := by
  intro n k hk
  by_contra hn
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  have ni : (n i : ℝ) ≠ 0 := by exact_mod_cast (show n i ≠ 0 from hi)
  let f : (I → ℝ) → ℝ := fun y => ∑ i, (n i : ℝ) * y i
  have cf : Continuous f :=
    continuous_finset_sum _ fun j _ => continuous_const.mul (continuous_apply _)
  have ne : (f ⁻¹' Set.Ioo (0:ℝ) 1).Nonempty := by
    let x : I → ℝ := Pi.single i ((1/2 : ℝ) / (n i : ℝ))
    have eq : f x = 1/2 := by
      unfold f
      rw [sum_eq_single i]
      · rw [show x i = _ from Pi.single_eq_same i _,mul_div_cancel₀ _ ni]
      · intro j _ hj
        rw [show x j = 0 from Pi.single_eq_of_ne hj _,mul_zero]
      · simp
    exact ⟨x,show f x ∈ Set.Ioo (0:ℝ) 1 by rw [eq]; constructor <;> norm_num⟩
  obtain ⟨v,hv⟩ := h.exists_mem_open (isOpen_Ioo.preimage cf) ne
  let z := v.1*k - ∑ j, n j * v.2 j
  have eq : f (stripMap θ v) = (z:ℝ) := by
    simp only [zsmul_eq_mul,mul_one] at hk
    simp only [f,stripMap,AddMonoidHom.coe_mk,ZeroHom.coe_mk,mul_sub,
      sum_sub_distrib,z,Int.cast_sub,Int.cast_mul,Int.cast_sum,← hk,mul_sum]
    congr 1
    apply sum_congr rfl
    intro j _
    ring
  change f (stripMap θ v) ∈ Set.Ioo (0:ℝ) 1 at hv
  rw [eq] at hv
  have ha : 0 < z := by exact_mod_cast hv.1
  have hb : z < 1 := by exact_mod_cast hv.2
  omega

variable {X J : Type} [Fintype J]

/-- Equation (4) in the product of the individual integer lattices. -/
def relationSet (N : Names J) (g : ∀ j, Lattice (N.coords.I j) →+ N.P) :
    Set (Grid N.coords) :=
  {v | Relates N.blocks N.anchor N.init (fun j => g j) v.toAdd}

/-- Equation (6) with explicit integer division. -/
def roundedLayout (time : X → J → ℤ) (C : Coordinates J) (x : X) : Grid C :=
  Multiplicative.ofAdd (fun j => rounded (C.θ j) ((time x j - C.d j) / C.q j))

/-- The residue test in (7) omits the auxiliary strip inequalities. -/
def roundedEvent (time : X → J → ℤ) (N : Names J)
    (g : ∀ j, Lattice (N.coords.I j) →+ N.P) : Set X :=
  {x | (∀ j, N.coords.q j ∣ time x j - N.coords.d j) ∧
    roundedLayout time N.coords x ∈ relationSet N g}

theorem roundedEvent_eq (time : X → J → ℤ) (N : Names J)
    (g : ∀ j, Lattice (N.coords.I j) →+ N.P) :
    roundedEvent time N g =
      Event time N.coords.d N.coords.q N.coords.θ N.blocks N.anchor N.init g := by
  ext x
  constructor
  · rintro ⟨res,rel⟩
    refine ⟨fun j => (time x j - N.coords.d j) / N.coords.q j,?_,rel⟩
    intro j
    rw [Int.mul_ediv_cancel' (res j)]
    omega
  · rintro ⟨m,eq,h⟩
    have e (j) : time x j - N.coords.d j = N.coords.q j * m j := by rw [eq]; ring
    refine ⟨fun j => ⟨m j,e j⟩,?_⟩
    have norm : (fun j => (time x j - N.coords.d j) / N.coords.q j) = m := by
      ext j
      rw [e, Int.mul_ediv_cancel_left _ (N.coords.pos j).ne']
    unfold roundedLayout
    simp_rw [fun j => congrFun norm j]
    exact h

def FixedRelation (time : X → J → ℤ) (ρ : ℕ → X → ℝ) : Prop :=
  ∃ (N : Names J) (g : ∀ j, Lattice (N.coords.I j) →+ N.P),
    (∀ j, Labels.Param.Nonresonant (N.coords.θ j)) ∧
    (∀ v, Lifts N.blocks (combine g v)) ∧
    (Set.range fun v => combine g (Pi.single N.i v) +ᵥ N.init N.i).Infinite ∧
    hatHaar (Grid N.coords) (closure (intoHat (Grid N.coords) '' relationSet N g)) = 0 ∧
    0 < limsup (fun n => mass (ρ n) (roundedEvent time N g)) atTop

theorem Obstruction.fixed_relation {time : X → J → ℤ} {ρ : ℕ → X → ℝ}
    (h : Obstruction time ρ) (law : ∀ n, prob (ρ n)) : FixedRelation time ρ := by
  obtain ⟨N,g,lift,inf,δ,hδ,hf⟩ := h
  obtain ⟨_,test⟩ := grid_tests N g (powerLift N g) lift inf
  refine ⟨N,g,fun j => strip_nonresonant (N.coords.dense j),lift,inf,test.null,?_⟩
  rw [← roundedEvent_eq time N g] at hf
  apply lt_of_lt_of_le hδ
  refine le_limsup_of_frequently_le hf ?_
  refine ⟨1,eventually_map.mpr (Eventually.of_forall fun n => ?_)⟩
  exact (weighted (law n)
    (u := (roundedEvent time N g).indicator fun _ => (1:ℝ))
    (fun x => by by_cases hx : x ∈ roundedEvent time N g <;> simp [hx])).2.2

end Dynamics.Joint.Strip
