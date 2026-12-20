import Mathlib.RingTheory.Filtration
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.GeomSum
import Mathlib.Tactic.Abel
import Dynamics.JSepBlocks
import Mathlib.GroupTheory.Subgroup.Centralizer

-- Source module Dynamics.JSepCycles
section
/-! Appendix B, elementary abelian layers.
We use ordered edges instead of alternating matrices and define
the boundary by taking the antisymmetric part. The argument works
over a general Noetherian ring. -/

namespace Dynamics.Joint.Lifting
open scoped Classical
noncomputable section

variable {R N I : Type} [CommRing R] [AddCommGroup N] [Module R N] [Fintype I]
  (x : I → R)

def boundary : (I × I → N) →ₗ[R] (I → N) where
  toFun z i := ∑ j, x j • (z (i,j) - z (j,i))
  map_add' a b := by
    ext i
    simp only [Pi.add_apply,add_sub_add_comm,smul_add,Finset.sum_add_distrib]
  map_smul' r z := by
    ext i
    simp only [Pi.smul_apply,RingHom.id_apply,← smul_sub,Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _

def diagonal (n : ℕ) : (I × I → N) →ₗ[R] (I × I → N) where
  toFun z i := (x i.1 ^ n * x i.2 ^ n) • z i
  map_add' a b := by ext i; simp only [Pi.add_apply,smul_add]
  map_smul' r z := by
    ext i
    simp only [Pi.smul_apply,RingHom.id_apply]
    exact smul_comm _ _ _

theorem boundary_diagonal (z : I × I → N) (n : ℕ) (i : I) :
    boundary x (diagonal x n z) i =
    x i ^ n • boundary (fun j => x j ^ (n+1)) z i := by
  change (∑ j, x j • ((x i ^ n * x j ^ n) • z (i,j) - (x j ^ n * x i ^ n) • z (j,i))) =
    x i ^ n • ∑ j, x j ^ (n+1) • (z (i,j) - z (j,i))
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [mul_comm (x j ^ n),← smul_sub,mul_smul,smul_comm (x j) (x i ^ n),pow_succ',mul_smul]

def ideal : Ideal R := Ideal.span (Set.range x)

theorem diagonal_mem (z : I × I → N) (n : ℕ) :
    diagonal x n z ∈ (ideal x) ^ (n+n) • (⊤ : Submodule R (I × I → N)) := by
  let piece (i : I × I) (j : I × I) := if j = i then z i else 0
  have exp : diagonal x n z = ∑ i : I × I, (x i.1 ^ n * x i.2 ^ n) • piece i := by
    ext i
    simp [diagonal,Finset.sum_apply,piece]
  rw [exp, pow_add]
  have hx (i : I) : x i ^ n ∈ ideal x ^ n :=
    Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i)) _
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem_smul (Ideal.mul_mem_mul (hx i.1) (hx i.2)) Submodule.mem_top

theorem cycles_deep [IsNoetherianRing R] [Module.Finite R N] :
    ∃ b : ℕ, ∀ n ≥ b, ∀ z : I × I → N,
    boundary (fun i => x i ^ (n+1)) z = 0 →
    diagonal x n z ∈ ideal x • LinearMap.ker (boundary x) := by
  let Z := LinearMap.ker (boundary x (N := N))
  obtain ⟨b,hb⟩ := (ideal x).exists_pow_inf_eq_pow_smul Z
  refine ⟨b+1,?_⟩
  intro n hn z hz
  have hz' : diagonal x n z ∈ Z := by
    apply LinearMap.mem_ker.mpr
    ext i
    rw [boundary_diagonal,hz,Pi.zero_apply,smul_zero]
  have he : diagonal x n z ∈ (ideal x) ^ (n+n) • (⊤ : Submodule R (I × I → N)) ⊓ Z :=
    ⟨diagonal_mem x z n,hz'⟩
  rw [hb _ (by omega)] at he
  have hl : (ideal x) ^ (n+n-b) ≤ ideal x :=
    Ideal.pow_le_self (by omega)
  exact (Submodule.smul_mono hl inf_le_right) he

end
end Dynamics.Joint.Lifting
end

-- Source module Dynamics.JSepDual
section
/-! The elementary abelian correction criterion. The dual vector space
can be infinite-dimensional over the coefficient field. -/

namespace Dynamics.Joint.Lifting
open scoped Classical
noncomputable section

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

theorem extend_factor (d : V →ₗ[K] W) (c : V →ₗ[K] K)
    (h : ∀ z, d z = 0 → c z = 0) :
    ∃ b : W →ₗ[K] K, ∀ z, b (d z) = c z := by
  have le : LinearMap.ker d ≤ LinearMap.ker c := fun z hz =>
    LinearMap.mem_ker.mpr (h z (LinearMap.mem_ker.mp hz))
  let b := ((LinearMap.ker d).liftQ c le).comp d.quotKerEquivRange.symm.toLinearMap
  obtain ⟨f,hf⟩ := b.exists_extend
  refine ⟨f,fun z => ?_⟩
  have e := LinearMap.congr_fun hf ⟨d z,LinearMap.mem_range_self d z⟩
  simp only [LinearMap.comp_apply,Submodule.subtype_apply,b,LinearEquiv.coe_coe,
    LinearMap.quotKerEquivRange_symm_apply_image] at e
  exact e

variable {R N I : Type} [CommRing R] [AddCommGroup N] [Module R N] [Fintype I]
  [Algebra K R] [Module K N] [IsScalarTower K R N]
  (x : I → R) (c : (I × I → N) →ₗ[K] K)

def defectIdeal : Ideal R where
  carrier := {r | ∀ z, boundary x z = 0 → c (r • z) = 0}
  zero_mem' := by intro z _; simp
  add_mem' := by
    intro a b ha hb z hz
    rw [add_smul,map_add,ha z hz,hb z hz,add_zero]
  smul_mem' := by
    intro a b hb z hz
    rw [smul_eq_mul,mul_comm,mul_smul]
    exact hb (a • z) (by rw [map_smul,hz,smul_zero])

omit [Algebra K R] [IsScalarTower K R N] in
theorem vanishes_on_ideal
    (hc : ∀ i z, boundary x z = 0 → c (x i • z) = 0)
    (v : I × I → N) (hv : v ∈ ideal x • LinearMap.ker (boundary x)) :
    c v = 0 := by
  have incl : ideal x ≤ defectIdeal x c := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hc i
  refine Submodule.smul_induction_on (p := fun v => c v = 0) hv ?_ ?_
  · intro a ha z hz
    exact (incl ha : ∀ z, boundary x z = 0 → c (a • z) = 0) z (LinearMap.mem_ker.mp hz)
  · intro a b ha hb
    rw [map_add,ha,hb,add_zero]

/-- Every sufficiently large power pulls back a functional annihilating
the indicated Koszul boundaries to a coboundary. -/
theorem dual_correction [IsNoetherianRing R] [Module.Finite R N]
    (hc : ∀ i z, boundary x z = 0 → c (x i • z) = 0) :
    ∃ b : ℕ, ∀ n ≥ b, ∃ f : (I → N) →ₗ[K] K, ∀ z : I × I → N,
      f (boundary (fun i => x i ^ (n+1)) z) = c (diagonal x n z) := by
  obtain ⟨b,hb⟩ := cycles_deep (N:=N) x
  refine ⟨b,fun n hn => ?_⟩
  let d := (boundary (N:=N) (fun i => x i ^ (n+1))).restrictScalars K
  let t := (diagonal (N:=N) x n).restrictScalars K
  exact extend_factor d (c.comp t)
    (fun z hz => vanishes_on_ideal x c hc _ (hb n hn z hz))

end
end Dynamics.Joint.Lifting
end

-- Source module Dynamics.JSepCocycle
section
/-! Direct form of the commutator correction in Appendix B. The equation is
written on all ordered triples. Each c i j and b i belongs to the full
linear dual of the finitely generated module N. -/

namespace Dynamics.Joint.Lifting
open scoped Classical
noncomputable section

variable {K R N I : Type} [Field K] [CommRing R] [AddCommGroup N]
  [Module K N] [Module R N] [Fintype I]
  (x : I → R) (c : I → I → N →ₗ[K] K)

def pairing : (I × I → N) →ₗ[K] K where
  toFun z := ∑ i, ∑ j, c i j (z (i,j))
  map_add' a b := by simp only [Pi.add_apply,map_add,Finset.sum_add_distrib]
  map_smul' r z := by simp only [Pi.smul_apply,map_smul,RingHom.id_apply,Finset.smul_sum]

def Cocycle : Prop :=
  ∀ i j k v, c i j (x k • v) = c i k (x j • v) - c j k (x i • v)

lemma contraction (hc : Cocycle x c) (k : I) (z : I × I → N) :
    pairing c (x k • z) = ∑ i, c i k (boundary x z i) := by
  change (∑ i, ∑ j, c i j (x k • z (i,j))) =
    ∑ i, c i k (∑ j, x j • (z (i,j) - z (j,i)))
  calc
    _ = ∑ i, ∑ j, (c i k (x j • z (i,j)) - c j k (x i • z (i,j))) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hc i j k (z (i,j))
    _ = _ := by
      simp only [Finset.sum_sub_distrib,smul_sub,map_sum,map_sub]
      exact congrArg (_ - ·) Finset.sum_comm

lemma boundary_edge (i j : I) (v : N) :
    boundary x (Pi.single (i,j) v) = Pi.single i (x j • v) - Pi.single j (x i • v) := by
  ext k
  change (∑ a, x a • ((Pi.single (i,j) v : I × I → N) (k,a) - (Pi.single (i,j) v : I × I → N) (a,k))) =
    (Pi.single i (x j • v) : I → N) k - (Pi.single j (x i • v) : I → N) k
  simp only [smul_sub,Finset.sum_sub_distrib]
  congr 1
  · by_cases h : k = i
    · subst k
      simp [Pi.single_apply]
    · simp [Pi.single_apply,h]
  · by_cases h : k = j
    · subst k
      simp [Pi.single_apply]
    · simp [Pi.single_apply,h]

lemma pairing_edge (i j : I) (v : N) (n : ℕ) :
    pairing c (diagonal x n (Pi.single (i,j) v)) = c i j ((x i ^ n * x j ^ n) • v) := by
  change (∑ a, ∑ b, c a b ((x a^n * x b^n) • ((Pi.single (i,j) v : I × I → N) (a,b)))) = _
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      simp [Pi.single_apply,hb]
    · simp
  · intro a _ ha
    simp [Pi.single_apply,ha]
  · simp

variable [Algebra K R] [IsScalarTower K R N] [IsNoetherianRing R] [Module.Finite R N]

/-- The dual commutators of the lifted powers are simultaneously
correctable for every sufficiently large n+1. -/
theorem simultaneous_correction (hc : Cocycle x c) :
    ∃ b : ℕ, ∀ n ≥ b, ∃ f : I → N →ₗ[K] K, ∀ i j v,
      c i j ((x i ^ n * x j ^ n) • v) =
        f i (x j ^ (n+1) • v) - f j (x i ^ (n+1) • v) := by
  have h (i : I) (z : I × I → N) (hz : boundary x z = 0) :
      pairing c (x i • z) = 0 := by
    rw [contraction x c hc,hz]
    simp
  obtain ⟨b,hb⟩ := dual_correction x (pairing c) h
  refine ⟨b,fun n hn => ?_⟩
  obtain ⟨f,hf⟩ := hb n hn
  refine ⟨fun i => f.comp (LinearMap.single K (fun _ : I => N) i),?_⟩
  intro i j v
  have e := hf (Pi.single (i,j) v)
  rw [boundary_edge,pairing_edge,map_sub] at e
  exact e.symm

end
end Dynamics.Joint.Lifting
end

-- Source module Dynamics.JSepPowers
section
namespace Dynamics.Joint.Lifting
open scoped Classical
noncomputable section

variable {K R N E : Type} [Field K] [CommRing R] [AddCommGroup N]
  [Module K N] [Module R N] [Algebra K R] [IsScalarTower K R N] [Group E]

abbrev Dual (K N : Type) [Field K] [AddCommGroup N] [Module K N] := N →ₗ[K] K

def trans (r : R) (a : Dual K N) : Dual K N where
  toFun v := a (r • v)
  map_add' v w := by rw [smul_add,map_add]
  map_smul' t v := by rw [smul_comm, map_smul]; rfl

@[simp] theorem trans_apply (r : R) (a : Dual K N) (v : N) : trans r a v = a (r • v) := rfl

theorem trans_mul (r s : R) (a : Dual K N) : trans r (trans s a) = trans (s * r) a := by
  ext v
  simp [mul_smul]

structure KernelMap (K N E : Type) [Field K] [AddCommGroup N] [Module K N] [Group E] where
  incl : Dual K N → E
  mul : ∀ u v, incl (u+v) = incl u * incl v
  inj : Function.Injective incl

variable (w : KernelMap K N E)

theorem KernelMap.zero : w.incl 0 = 1 := by
  have h := w.mul 0 0
  rw [add_zero] at h
  exact (mul_left_cancel (show w.incl 0 * w.incl 0 = w.incl 0 * 1 from by rw [← h,mul_one]))

def Acts (g : E) (t : R) : Prop := ∀ a, g * w.incl a = w.incl (trans t a) * g

theorem Acts.pow {g : E} {t : R} (h : Acts w g t) (m : ℕ) : Acts w (g^m) (t^m) := by
  intro a
  induction m with
  | zero =>
    have he : trans (1:R) a = a := by ext x; simp
    simp [he]
  | succ m ih =>
    rw [pow_succ',mul_assoc,ih,← mul_assoc,h,trans_mul,mul_assoc,← pow_succ]

omit [Algebra K R] [IsScalarTower K R N] [Module R N] in
theorem reverse {g h : E} {a : Dual K N} (e : g * h = w.incl a * (h*g)) :
    h * g = w.incl (-a) * (g*h) := by
  rw [e,← mul_assoc,← w.mul,neg_add_cancel,w.zero,one_mul]

theorem one_power {g h : E} {t : R} (act : Acts w g t) {a : Dual K N}
    (e : g * h = w.incl a * (h*g)) (m : ℕ) :
    g^m * h = w.incl (trans (∑ i ∈ Finset.range m, t ^ i) a) * (h*g^m) := by
  induction m with
  | zero =>
    have he : trans (0:R) a = 0 := by ext x; simp
    simp [he,w.zero]
  | succ m ih =>
    let s := ∑ i ∈ Finset.range m, t ^ i
    have he : trans (t * s + 1) a = trans t (trans s a) + a := by
      ext v
      simp [mul_comm t s,add_smul,mul_smul]
    rw [pow_succ',mul_assoc,ih,← mul_assoc,act,mul_assoc,← mul_assoc g h,e,
      mul_assoc (w.incl a),mul_assoc h,← mul_assoc,← w.mul,geom_sum_succ,he]

theorem both_powers {g h : E} {t u : R} (ag : Acts w g t) (ah : Acts w h u)
    {a : Dual K N} (e : g * h = w.incl a * (h*g)) (m : ℕ) :
    g^m * h^m = w.incl (trans ((∑ i ∈ Finset.range m, t ^ i) * (∑ i ∈ Finset.range m, u ^ i)) a)
      * (h^m*g^m) := by
  have ht := reverse w (one_power w ah (reverse w (one_power w ag e m)) m)
  have hneg (s : R) (b : Dual K N) : -trans s (-b) = trans s b := by ext x; simp
  rw [hneg,trans_mul] at ht
  exact ht

end
end Dynamics.Joint.Lifting
end

-- Source module Dynamics.JSepAssoc
section
namespace Dynamics.Joint.Lifting
open scoped Classical
noncomputable section

variable {K R N E I : Type} [Field K] [CommRing R] [AddCommGroup N]
  [Module K N] [Module R N] [Algebra K R] [IsScalarTower K R N] [Group E]
  (w : KernelMap K N E) (x : I → R) (g : I → E) (c : I → I → Dual K N)

/-- Reversing the product of three lifts along its two reduced words
gives the cocycle relation, with no topology assumed on the extension. -/
theorem swapping_cocycle (act : ∀ i, Acts w (g i) (x i + 1))
    (ex : ∀ i j, g i * g j = w.incl (c i j) * (g j * g i)) : Cocycle x c := by
  intro i j k v
  have h₁ : g i * g j * g k =
      w.incl (c i j + (trans (x j + 1) (c i k) + c j k)) * (g k * (g j * g i)) := by
    rw [ex i j,mul_assoc,mul_assoc,ex i k,← mul_assoc (g j),act j,mul_assoc (w.incl (trans _ _)),
      ← mul_assoc (g j) (g k),ex j k,mul_assoc (w.incl (c j k)),mul_assoc (g k),w.mul,w.mul,
      mul_assoc,mul_assoc]
  have h₂ : g i * g j * g k =
      w.incl (trans (x i + 1) (c j k) + (c i k + trans (x k + 1) (c i j))) * (g k * (g j * g i)) := by
    rw [mul_assoc,ex j k,← mul_assoc (g i),act i,mul_assoc (w.incl (trans _ _)),
      ← mul_assoc (g i) (g k),ex i k,mul_assoc (w.incl (c i k)),mul_assoc (g k),ex i j,
      ← mul_assoc (g k),act k,w.mul,w.mul,mul_assoc,mul_assoc,mul_assoc]
  have h := LinearMap.congr_fun (w.inj (mul_right_cancel (h₁.symm.trans h₂))) v
  simp only [LinearMap.add_apply,trans_apply,add_smul,one_smul,map_add] at h
  rw [eq_sub_iff_add_eq]
  apply add_left_cancel (a:=c i j v + c i k v + c j k v)
  symm
  calc
    _ = (c i j v + ((c i k (x j • v) + c i k v) + c j k v)) := by abel
    _ = _ := by rw [h]; abel

theorem commute_adjusted {a b : E} {s t : R}
    (ha : Acts w a (s + 1)) (hb : Acts w b (t + 1)) (u v d : Dual K N)
    (e : a * b = w.incl d * (b * a))
    (eq : ∀ z, d z = u (t • z) - v (s • z)) :
    Commute (w.incl u * a) (w.incl v * b) := by
  have h : u + (trans (s+1) v + d) = v + trans (t+1) u := by
    ext z
    simp only [LinearMap.add_apply,trans_apply,add_smul,one_smul,map_add,eq]
    abel
  show w.incl u * a * (w.incl v * b) = w.incl v * b * (w.incl u * a)
  rw [mul_assoc,← mul_assoc a,ha,mul_assoc (w.incl (trans _ _)),e,
    mul_assoc (w.incl v),← mul_assoc b,hb,mul_assoc (w.incl (trans _ u)),
    ← mul_assoc (w.incl (trans _ v)),← w.mul,← mul_assoc,← w.mul,h,w.mul,mul_assoc]

end
end Dynamics.Joint.Lifting
end

-- Source module Dynamics.JSepElementary
section
/-! Commuting lifts for the whole elementary abelian layer of Lemma B.1.
N may be infinite-dimensional as a vector space. Use the full linear
dual and a Noetherian coefficient domain, as for a Laurent module. -/

namespace Dynamics.Joint.Lifting
open scoped Classical
noncomputable section

variable {K R N E I : Type} [Field K] [CommRing R] [IsDomain R]
  (p : ℕ) [Fact p.Prime] [CharP R p]

theorem geom_power (x : R) {r : ℕ} (hr : 0 < r) :
    (∑ i ∈ Finset.range (p^r), (x+1) ^ i) = x ^ (p^r-1) := by
  have hp : p.Prime := Fact.out
  have he : 1 < p^r := one_lt_pow₀ hp.one_lt hr.ne'
  by_cases hx : x = 0
  · have hz : (p:R) = 0 := CharP.cast_eq_zero R p
    rw [hx,zero_add,zero_pow (by omega : p ^ r - 1 ≠ 0)]
    simp [hz,hr.ne']
  apply mul_right_cancel₀ hx
  have hg := geom_sum_mul (x + 1) (p ^ r)
  rw [add_sub_cancel_right,add_pow_char_pow,one_pow,add_sub_cancel_right] at hg
  rw [hg,← pow_succ,Nat.sub_add_cancel he.le]

variable [AddCommGroup N] [Module K N] [Module R N] [Algebra K R]
    [IsScalarTower K R N] [Group E] [Fintype I] [IsNoetherianRing R] [Module.Finite R N]
    (w : KernelMap K N E) (x : I → R) (g : I → E) (c : I → I → Dual K N)

/-- Given the action on the dual and the kernel-valued multiplication
defects, corrections of a common prime power commute pairwise. -/
theorem commuting_powers (act : ∀ i, Acts w (g i) (x i + 1))
    (ex : ∀ i j, g i * g j = w.incl (c i j) * (g j * g i)) :
    ∃ r : ℕ, 0 < r ∧ ∃ f : I → Dual K N, ∀ i j,
      Commute (w.incl (f i) * (g i) ^ (p ^ r)) (w.incl (f j) * (g j) ^ (p ^ r)) := by
  obtain ⟨b,hb⟩ := simultaneous_correction x c (swapping_cocycle w x g c act ex)
  let r := b+1
  have hr : 0 < r := Nat.succ_pos b
  have hp : p.Prime := Fact.out
  have hm : r < p^r := Nat.lt_pow_self hp.one_lt
  obtain ⟨f,hf⟩ := hb (p^r-1) (by unfold r at *; omega)
  refine ⟨r,hr,f,fun i j => ?_⟩
  have a (k : I) : Acts w (g k ^ (p^r)) (x k ^ (p^r) + 1) := by
    have e := (act k).pow w (p^r)
    rw [add_pow_char_pow,one_pow] at e
    exact e
  have d := both_powers w (act i) (act j) (ex i j) (p^r)
  rw [geom_power p _ hr,geom_power p _ hr] at d
  apply commute_adjusted w (a i) (a j) _ _ _ d
  intro z
  have e := hf i j z
  rw [Nat.sub_add_cancel (by omega : 1 ≤ p^r)] at e
  exact e

end
end Dynamics.Joint.Lifting
end

-- Source module Dynamics.JSepLift
section
/-! A finite-kernel case of Appendix B. No commutativity of the original
lifts is required. Conjugation by a lift acts as a permutation on every
fiber, so one uniform power is central. A second power kills its
multiplication defect. -/

namespace Dynamics.Joint
open scoped Classical
noncomputable section

variable {E Γ : Type} [Group E] [CommGroup Γ] (p : E →* Γ)

def twist (g h : E) : Equiv.Perm p.ker where
  toFun z := ⟨g * z.val * h * g⁻¹ * h⁻¹,by
    have he := MonoidHom.mem_ker.mp z.property
    simp [MonoidHom.mem_ker,map_mul,he,mul_right_comm (p g) (p h) _]⟩
  invFun z := ⟨g⁻¹ * z.val * h * g * h⁻¹,by
    have he := MonoidHom.mem_ker.mp z.property
    simp [MonoidHom.mem_ker,map_mul,he,mul_right_comm (p g)⁻¹ (p h) _]⟩
  left_inv z := by
    apply Subtype.ext
    change g⁻¹ * (g * z.val * h * g⁻¹ * h⁻¹) * h * g * h⁻¹ = z.val
    simp only [mul_assoc,inv_mul_cancel,mul_one,one_mul,inv_mul_cancel_left,mul_inv_cancel]
  right_inv z := by
    apply Subtype.ext
    change g * (g⁻¹ * z.val * h * g * h⁻¹) * h * g⁻¹ * h⁻¹ = z.val
    simp only [mul_assoc,inv_mul_cancel,mul_one,one_mul,mul_inv_cancel_left,mul_inv_cancel,
      inv_mul_cancel_left]

theorem twist_pow (g h : E) (m : ℕ) :
    ((twist p g h ^ m) 1).val * h * g ^ m = g ^ m * h := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pow_succ']
    let z := (twist p g h ^ n) 1
    change g * z.val * h * g⁻¹ * h⁻¹ * h * (g * g ^ n) = g * g ^ n * h
    rw [inv_mul_cancel_right, mul_assoc _ g⁻¹, inv_mul_cancel_left,
      mul_assoc g z.val, mul_assoc g (z.val*h),show z.val * h * g ^ n = _ from ih,mul_assoc]

theorem central_power (g h : E) :
    Commute (g ^ Nat.card (Equiv.Perm p.ker)) h := by
  have he := twist_pow p g h (Nat.card (Equiv.Perm p.ker))
  rw [pow_card_eq_one'] at he
  simpa [Commute,SemiconjBy] using he.symm

theorem kill_defect (x y : E) (eq : p x = p y) (com : Commute x y) :
    x ^ Nat.card p.ker = y ^ Nat.card p.ker := by
  let z : p.ker := ⟨x*y⁻¹,by simp [MonoidHom.mem_ker,eq]⟩
  have he : (x*y⁻¹)^Nat.card p.ker = 1 := by
    change (z ^ Nat.card p.ker).val = 1
    rw [pow_card_eq_one']
    rfl
  rw [com.inv_right.mul_pow,inv_pow,mul_inv_eq_one] at he
  exact he

/-- A simultaneous commuting lift after a common power, valid for
arbitrary extensions of abelian groups by finite groups. -/
theorem section_of_finite_kernel [Finite p.ker] (sur : Function.Surjective p) :
    ∃ D : ℕ, 0 < D ∧ ∃ s : Γ →* E, ∀ x, p (s x) = x ^ D := by
  choose u hu using sur
  let m := Nat.card (Equiv.Perm p.ker)
  let n := Nat.card p.ker
  let v (x : Γ) := (u x)^m
  have central (x : Γ) (y : E) : Commute (v x) y := central_power p (u x) y
  have mul (x y : Γ) : (v (x * y)) ^ n = v x ^ n * v y ^ n := by
    rw [← (central x (v y)).mul_pow]
    apply kill_defect p _ _ _ (central (x*y) (v x * v y))
    simp only [v,map_mul,map_pow,hu,mul_pow]
  refine ⟨m*n,Nat.mul_pos Nat.card_pos Nat.card_pos,MonoidHom.mk' (fun x => v x ^ n) mul,?_⟩
  intro x
  change p ((u x ^ m)^n) = x ^ (m*n)
  rw [map_pow,map_pow,hu,pow_mul]

end
end Dynamics.Joint
end

-- Source module Dynamics.JSepFinite
section
/-! Finite block separation for extensions with finite kernel. The lift
group E need not be commutative. The projection records the exponents
even for lifts acting trivially on the blocks. -/

namespace Dynamics.Joint
open MeasureTheory
open scoped Classical
noncomputable section

variable {M W I Γ E : Type} [AddCommGroup M] [CommGroup W] [Fintype I]
  {U : I → Type} [∀ i, CommGroup (U i)]
  [CommGroup Γ] [Group.FG Γ] [Group E]
  (B : W → Set M) (C : ∀ i, U i → Set M) (F : Set M)
  [Group.FG W] [Group.FG ((∀ i, U i) × W)] [IsMulTorsionFree ((∀ i, U i) × W)]

theorem finite_kernel_null
    (hb : BlockOrbit B) (bfin : ∀ w, (B w).Finite) (cfin : ∀ i u, (C i u).Finite) (ff : F.Finite)
    (p : E →* Γ) [Finite p.ker] (sur : Function.Surjective p)
    (A : Representation ℤ E M) (ρ : W →* Γ) (σ : ∀ i, U i →* Γ)
    (bact : ∀ u w e, p e = ρ w → B (u * w) = (A e) '' B u)
    (cact : ∀ i u w e, p e = σ i w → C i (u * w) = (A e) '' C i u) :
    hatHaar _ (closure (intoHat _ '' blockRelation B C F)) = 0 := by
  obtain ⟨D,hD,s,hs⟩ := section_of_finite_kernel p sur
  apply block_null B C F hb bfin cfin ff hD (A.comp s) ρ σ
  · intro u w
    exact bact u (w^D) (s (ρ w)) (by rw [hs,map_pow])
  · intro i u w
    exact cact i u (w^D) (s (σ i w)) (by rw [hs,map_pow])

/-- Without rescaling, a common commuting representation suffices. -/
theorem commuting_blocks_null
    (hb : BlockOrbit B) (bfin : ∀ w, (B w).Finite) (cfin : ∀ i u, (C i u).Finite) (ff : F.Finite)
    (A : Representation ℤ Γ M) (ρ : W →* Γ) (σ : ∀ i, U i →* Γ)
    (bact : ∀ u w, B (u * w) = (A (ρ w)) '' B u)
    (cact : ∀ i u w, C i (u * w) = (A (σ i w)) '' C i u) :
    hatHaar _ (closure (intoHat _ '' blockRelation B C F)) = 0 := by
  exact block_null B C F hb bfin cfin ff (D:=1) (by decide) A ρ σ
    (by simpa only [pow_one] using bact) (by simpa only [pow_one] using cact)

end
end Dynamics.Joint
end

-- Source module Dynamics.JSepSection
section
namespace Dynamics.Joint.Lifting
open scoped Classical
noncomputable section

variable {I Γ E : Type} [CommGroup Γ] [Group E] [Fintype I]

/-- Lattice coordinates with multiplicative parameters. -/
structure Chart (I Γ : Type) [Fintype I] [CommGroup Γ] where
  axis : I → Γ
  coeff : I → Γ → ℤ
  add : ∀ i x y, coeff i (x*y) = coeff i x + coeff i y
  reconstruct : ∀ x, (∏ i, axis i ^ (coeff i x)) = x

theorem section_of_generators (π : E →* Γ) (C : Chart I Γ) (v : I → E)
    (comm : ∀ i j, Commute (v i) (v j)) (m : ℕ) (epi : ∀ i, π (v i) = C.axis i ^ m) :
    ∃ s : Γ →* E, ∀ x, π (s x) = x ^ m := by
  let B := Subgroup.closure (Set.range v)
  letI : CommGroup B := Subgroup.closureCommGroupOfComm (k:=Set.range v) (by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    exact comm i j)
  let w : I → B := fun i => ⟨v i, Subgroup.subset_closure ⟨i,rfl⟩⟩
  let f : Γ → B := fun x => ∏ i, (w i) ^ C.coeff i x
  have hf (x y : Γ) : f (x*y) = f x * f y := by
    simp only [f,C.add,zpow_add, Finset.prod_mul_distrib]
  refine ⟨B.subtype.comp (MonoidHom.mk' f hf),fun x => ?_⟩
  change (π.comp B.subtype) (∏ i, (w i) ^ C.coeff i x) = _
  rw [map_prod]
  calc
    _ = ∏ i, (C.axis i ^ C.coeff i x) ^ m := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [map_zpow]
      change (π (v i)) ^ C.coeff i x = _
      rw [epi, ← zpow_natCast,← zpow_natCast,← zpow_mul, ← zpow_mul, mul_comm]
    _ = _ := by rw [Finset.prod_pow,C.reconstruct]

variable {K R N : Type} [Field K] [CommRing R] [IsDomain R]
    (p : ℕ) [Fact p.Prime] [CharP R p] [AddCommGroup N] [Module K N] [Module R N]
    [Algebra K R] [IsScalarTower K R N] [IsNoetherianRing R] [Module.Finite R N]

/-- The elementary dual-kernel case of the virtual section in Appendix B.
Only the generator action and the identification of the kernel are inputs.
The kernel need not be finite or the lifts commute. -/
theorem elementary_section (π : E →* Γ) (C : Chart I Γ)
    (w : KernelMap K N E) (ker : ∀ e, π e = 1 ↔ ∃ a, w.incl a = e)
    (x : I → R) (g : I → E) (hg : ∀ i, π (g i) = C.axis i)
    (act : ∀ i, Acts w (g i) (x i + 1)) :
    ∃ r : ℕ, 0 < r ∧ ∃ s : Γ →* E, ∀ u, π (s u) = u ^ (p^r) := by
  have he (i j : I) : ∃ a, w.incl a = g i * g j * (g j * g i)⁻¹ := by
    apply (ker _).mp
    simp only [map_mul,map_inv,hg,mul_comm (C.axis j) (C.axis i),mul_inv_cancel]
  choose c h using he
  have swap (i j : I) : g i * g j = w.incl (c i j) * (g j * g i) := by
    rw [h,inv_mul_cancel_right]
  obtain ⟨r,hr,f,hf⟩ := commuting_powers p w x g c act swap
  refine ⟨r,hr,section_of_generators π C _ hf (p^r) (fun i => ?_)⟩
  rw [map_mul,(ker _).mpr ⟨f i,rfl⟩,one_mul,map_pow,hg]

end
end Dynamics.Joint.Lifting
end

-- Source module Dynamics.JSepCenterless
section
/-! Correction on a product of centerless factors. The input chart
trivializes the outer transport on the restricted lattice. The inner
twists are arbitrary functions of the coordinate. -/

namespace Dynamics.Joint.Lifting
noncomputable section
open scoped Classical

variable {Γ E I S J : Type} [CommGroup Γ] [Group E] [Group S] [Fintype I]
    (π : E →* Γ)

def TrivialCenter (S : Type) [Group S] := ∀ a : S, (∀ b : S, a * b = b * a) → a = 1

structure ProductKernel (π : E →* Γ) (J S : Type) [Group S] where
  read : E → J → S
  mul : ∀ a b, π a = 1 → π b = 1 → ∀ j, read (a*b) j = read a j * read b j
  inv : ∀ a, π a = 1 → ∀ j, read (a⁻¹) j = (read a j)⁻¹
  onto : ∀ f : J → S, ∃ a, π a = 1 ∧ read a = f
  inj : ∀ a b, π a = 1 → π b = 1 → (∀ j, read a j = read b j) → a = b

variable (k : ProductKernel π J S)

theorem same_conjugation (h : TrivialCenter S)
    {a b : E} (p : π a = π b)
    (eq : ∀ z, π z = 1 → ∀ j, k.read (a*z*a⁻¹) j = k.read (b*z*b⁻¹) j) :
    a = b := by
  let c := b⁻¹ * a
  have hp : π c = 1 := by simp [c,p]
  have hc (z : E) (hz : π z = 1) : c * z = z * c := by
    have e := k.inj _ _ (show π (a*z*a⁻¹) = 1 by simp [hz])
      (show π (b*z*b⁻¹) = 1 by simp [hz]) (eq z hz)
    have e' := congrArg (fun y => b⁻¹ * y * a) e
    simpa [c,mul_assoc] using e'
  have he (j : J) : k.read c j = 1 := by
    apply h
    intro y
    obtain ⟨z,hz,hread⟩ := k.onto (fun _ => y)
    have t := congrArg (fun z => k.read z j) (hc z hz)
    simp only [k.mul _ _ hp hz,k.mul _ _ hz hp,hread] at t
    exact t
  have e : c = 1 := by
    apply k.inj _ _ hp (map_one π)
    intro j
    have t := k.mul 1 1 (map_one π) (map_one π) j
    rw [one_mul] at t
    rw [he j]
    exact mul_left_cancel (show k.read 1 j * 1 = k.read 1 j * k.read 1 j by rw [mul_one,← t])
  exact (inv_mul_eq_one.mp e).symm

theorem centerless_section (h : TrivialCenter S)
    (C : Chart I Γ) (D : ℕ) (g : I → E) (hg : ∀ i, π (g i) = (C.axis i)^D)
    (f : I → J → J) (comm : ∀ i l j, f i (f l j) = f l (f i j)) (u : I → J → S)
    (transport : ∀ i z, π z = 1 → ∀ j,
      k.read (g i * z * (g i)⁻¹) j = u i j * k.read z (f i j) * (u i j)⁻¹) :
    ∃ s : Γ →* E, ∀ x, π (s x) = x ^ D := by
  choose d hd ed using fun i => k.onto (fun j => (u i j)⁻¹)
  let v (i : I) := d i * g i
  have hv (i : I) : π (v i) = C.axis i ^ D := by rw [show v i = _ from rfl,map_mul,hd,hg,one_mul]
  have pure (i : I) (z : E) (hz : π z = 1) (j : J) :
      k.read (v i * z * (v i)⁻¹) j = k.read z (f i j) := by
    have h0 : π (g i*z*(g i)⁻¹) = 1 := by simp [hz]
    have he : v i * z * (v i)⁻¹ = d i * (g i*z*(g i)⁻¹) * (d i)⁻¹ := by
      simp [v,mul_assoc]
    rw [he,k.mul _ _ (by rw [map_mul,hd,h0,mul_one]) (by rw [map_inv,hd,inv_one]),
      k.mul _ _ (hd i) h0,k.inv _ (hd i),ed,transport i z hz]
    simp [mul_assoc]
  refine section_of_generators π C v (fun i l => ?_) D hv
  apply same_conjugation π k h (by rw [map_mul π (v i) (v l),map_mul π (v l) (v i),mul_comm])
  intro z hz j
  have r (a b : I) : k.read (v a * v b * z * (v a * v b)⁻¹) j = k.read z (f b (f a j)) := by
    rw [show v a * v b * z * (v a * v b)⁻¹ = v a * (v b * z * (v b)⁻¹) * (v a)⁻¹ by simp [mul_assoc],
      pure _ _ (by simp [hz]),pure _ _ hz]
  rw [r,r,comm]

end
end Dynamics.Joint.Lifting
end
