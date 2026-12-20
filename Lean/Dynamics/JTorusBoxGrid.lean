import Dynamics.JTorusBox
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

open Filter MeasureTheory Topology
open scoped BigOperators Classical Function
noncomputable section
namespace Dynamics.JointRotation

open Dynamics.Joint.Strip
variable {J ι G : Type} [Fintype J] [Fintype ι] [Group G] [Fintype G]

def primary (c : Coordinates J) (v : Grid c) (j : J) : ℤ :=
  ((Multiplicative.toAdd v) j).1

def address (c : Coordinates J) (m : J → ℕ) (v : Grid c) : Res m :=
  fun j => Multiplicative.ofAdd ((c.d j + c.q j * primary c v j : ℤ) : ZMod (m j))

omit [Fintype J] in
theorem address_shift (c : Coordinates J) (m : J → ℕ) (u v : Grid c) :
    address c m (u*v) = (address c m u / address c m 1) * address c m v := by
  funext j
  have h : primary c (u*v) j = primary c u j + primary c v j := rfl
  have h₁ : primary c 1 j = 0 := rfl
  change Multiplicative.ofAdd ((c.d j + c.q j * primary c (u*v) j : ℤ) : ZMod (m j)) =
    Multiplicative.ofAdd (((c.d j + c.q j * primary c u j : ℤ) : ZMod (m j)) -
      ((c.d j + c.q j * primary c 1 j : ℤ) : ZMod (m j)) +
      ((c.d j + c.q j * primary c v j : ℤ) : ZMod (m j)))
  rw [h,h₁]
  congr 1
  push_cast
  ring

omit [Fintype J] in
theorem address_separates (c : Coordinates J) (q : Grid c →* G)
    (horiz : ∀ v w, (∀ j, primary c v j = primary c w j) → q v = q w)
    (v w : Grid c)
    (eq : address c (fun j => (c.q j).toNat * Fintype.card G) v =
          address c (fun j => (c.q j).toNat * Fintype.card G) w) :
    q v = q w := by
  have hd (j) : (Fintype.card G : ℤ) ∣ primary c w j - primary c v j := by
    have h := congrFun eq j
    have hc := (ZMod.intCast_eq_intCast_iff_dvd_sub
      (c.d j + c.q j * primary c v j) (c.d j + c.q j * primary c w j)
      ((c.q j).toNat * Fintype.card G)).mp (Multiplicative.ofAdd.injective h)
    rw [Nat.cast_mul,Int.toNat_of_nonneg (c.pos j).le,add_sub_add_left_eq_sub,
      ← mul_sub] at hc
    exact (mul_dvd_mul_iff_left (c.pos j).ne').mp hc
  choose b hb using hd
  let u : Grid c := Multiplicative.ofAdd (fun j => (b j,fun _ => 0))
  have heq : q w = q (u ^ Fintype.card G * v) := by
    apply horiz
    intro j
    have hw : primary c (u ^ Fintype.card G * v) j = Fintype.card G • b j + primary c v j := by
      change _ = _
      unfold primary
      change (((Fintype.card G • Multiplicative.toAdd u) + Multiplicative.toAdd v) j).1 = _
      simp [u]
    rw [hw,nsmul_eq_mul]
    exact sub_eq_iff_eq_add.mp (hb j)
  rw [heq,map_mul,map_pow,pow_card_eq_one,one_mul]

theorem boxes_no_auxiliary (c : Coordinates J) (e : J ↪ ι ⊕ ι)
    (empty : ∀ j, IsEmpty (c.I j)) : Boxes c e := by
  intro G _ _ q sur
  let m := fun j => (c.q j).toNat * Fintype.card G
  letI nz : ∀ j, NeZero (m j) := fun j =>
    ⟨(Nat.mul_pos (show 0 < (c.q j).toNat by have := c.pos j; omega) Fintype.card_pos).ne'⟩
  let K := Res m
  letI : TopologicalSpace K := ⊥
  letI : DiscreteTopology K := ⟨rfl⟩
  letI : IsTopologicalGroup K := {
    continuous_mul := continuous_of_discreteTopology
    continuous_inv := continuous_of_discreteTopology }
  letI : MeasurableSpace K := borel K
  letI : BorelSpace K := ⟨rfl⟩
  let C : TopologicalSpace.PositiveCompacts K :=
    ⟨⟨Set.univ, isCompact_univ⟩, by rw [interior_univ]; exact Set.univ_nonempty⟩
  let μ : Measure K := Measure.haarMeasure C
  letI : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self (K₀ := C)⟩
  let V := fiberBox q (address c m)
  have hh : ∀ v w, (∀ j, primary c v j = primary c w j) → q v = q w := by
    intro v w h
    apply congrArg q
    apply Multiplicative.toAdd.injective
    funext j
    exact Prod.ext (h j) (funext fun i => (empty j).false i |>.elim)
  refine ⟨K,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,μ,inferInstance,inferInstance,
    (fun i => keys m e (.inl i)),(fun i => keys m e (.inr i)),V,V,
    res_separates m,(walk_residue_surjective m e).denseRange,
    (fun i => isClosed_discrete _),(fun i => isOpen_discrete _), (fun _ => Set.Subset.rfl),
    ?_,fiber_eq q (address c m) sur (address_shift c m) μ,?_⟩
  · intro i j hij
    apply Set.disjoint_left.mpr
    rintro x ⟨v,rfl,hv⟩ ⟨w,rfl,hw⟩
    exact hij (address_separates c q hh v w (hv.trans hw.symm))
  · intro n v hn
    refine ⟨v,rfl,?_⟩
    funext j
    rw [walk_residue,hn.1 j]
    rfl

