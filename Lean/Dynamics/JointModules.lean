import Dynamics.Joint
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Ideal.Quotient.Index
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Ideal.Over
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.Tactic.Linarith

/-!
# Finite module quotients for Theorem C

This proves the commutative algebra input to the finite reduction for the
whole class of finite type rings over the integers, even with zero divisors.
Use the Artin–Rees characterization of the intersection of the powers of an
ideal instead of passing through the localized module.
-/

namespace Dynamics.Joint

theorem jacobson_int : IsJacobsonRing ℤ := by
  apply isJacobsonRing_iff_prime_eq.mpr
  intro P hP
  by_cases h : P = ⊥
  · subst P
    refine bot_unique (fun x hx => ?_)
    rw [Submodule.mem_bot]
    have hm : 3 * x + 1 - 1 ∈ (⊥ : Ideal ℤ).jacobson := by
      rw [add_sub_cancel_right]
      exact Ideal.mul_mem_left _ _ hx
    rcases Int.isUnit_iff.mp (Ideal.isUnit_of_sub_one_mem_jacobson_bot _ hm) with hu|hu <;> omega
  · letI : P.IsMaximal := hP.isMaximal h
    exact Ideal.jacobson_eq_self_of_isMaximal

theorem finite_field_of_finite_type (F : Type*) [Field F] [Algebra.FiniteType ℤ F] :
    Finite F := by
  letI : IsJacobsonRing ℤ := jacobson_int
  letI : Module.Finite ℤ F := finite_of_finite_type_of_isJacobsonRing ℤ F
  let P := (⊥ : Ideal F).under ℤ
  letI : (⊥ : Ideal F).IsMaximal := Ideal.bot_isMaximal
  have hm : P.IsMaximal := Ideal.IsMaximal.under ℤ (⊥ : Ideal F)
  have hn : P ≠ ⊥ := by
    intro h
    rw [h] at hm
    have hne : Ideal.span ({2} : Set ℤ) ≠ ⊥ := by simp
    apply hne.symm
    apply hm.eq_of_le _ bot_le
    intro ht
    have hu := Ideal.span_singleton_eq_top.mp ht
    simp [Int.isUnit_iff] at hu
  letI : Finite (ℤ ⧸ P) := Ideal.finiteQuotientOfFreeOfNeBot P hn
  letI : Subsingleton (F ⧸ (⊤ : Submodule ℤ F)) := by
    constructor
    intro x y
    induction x using Submodule.Quotient.induction_on with
    | _ x =>
      induction y using Submodule.Quotient.induction_on with
      | _ y => exact (Submodule.Quotient.eq _).mpr Submodule.mem_top
  have hfin := Submodule.finite_quotient_smul P (Module.Finite.fg_top (R := ℤ) (M := F))
  have hzero : P • (⊤ : Submodule ℤ F) ≤ ⊥ := by
    apply Submodule.smul_le.mpr
    intro r hr x _
    have he : algebraMap ℤ F r = 0 := hr
    rw [Submodule.mem_bot, Algebra.smul_def,he,zero_mul]
  apply Finite.of_injective (P • (⊤ : Submodule ℤ F)).mkQ
  intro x y hxy
  exact sub_eq_zero.mp (hzero ((Submodule.Quotient.eq _).mp hxy))


variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

theorem finite_top_quotient (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] :
    Finite (M ⧸ (⊤ : Submodule R M)) := by
  letI : Subsingleton (M ⧸ (⊤ : Submodule R M)) := by
    constructor
    intro x y
    induction x using Submodule.Quotient.induction_on with
    | _ x =>
      induction y using Submodule.Quotient.induction_on with
      | _ y => exact (Submodule.Quotient.eq _).mpr Submodule.mem_top
  infer_instance

variable [Algebra.FiniteType ℤ R] [Module.Finite R M]

theorem finite_residue (P : Ideal R) (hP : P.IsMaximal) : Finite (R ⧸ P) := by
  letI : Field (R ⧸ P) := Ideal.Quotient.field P
  exact finite_field_of_finite_type _

theorem survives_power (x : M) (hx : x ≠ 0) :
    ∃ (P : Ideal R) (n : ℕ), P.IsMaximal ∧
      x ∉ P ^ n • (⊤ : Submodule R M) ∧ Finite (M ⧸ (P ^ n • (⊤ : Submodule R M))) := by
  letI := Algebra.FiniteType.isNoetherianRing ℤ R
  have ha : (Submodule.span R {x}).annihilator ≠ ⊤ := by
    intro he
    have h := (Submodule.mem_annihilator_span_singleton x (1 : R)).mp (by rw [he]; trivial)
    exact hx (by simpa using h)
  obtain ⟨P,hP,hs⟩ := Ideal.exists_le_maximal _ ha
  have hn : x ∉ (⨅ n : ℕ, P ^ n • ⊤ : Submodule R M) := by
    intro h
    obtain ⟨r,hr⟩ := (P.mem_iInf_smul_pow_eq_bot_iff x).mp h
    have hc : (1 : R) - r.val ∈ P := hs ((Submodule.mem_annihilator_span_singleton x _).mpr
      (by rw [sub_smul,one_smul,hr,sub_self]))
    exact hP.ne_top ((Ideal.eq_top_iff_one _).mpr (by simpa using P.add_mem hc r.property))
  rw [Submodule.mem_iInf] at hn
  push_neg at hn
  obtain ⟨n,h⟩ := hn
  letI : Finite (R ⧸ P) := finite_residue P hP
  letI := Ideal.finite_quotient_pow (IsNoetherian.noetherian P) n
  letI := finite_top_quotient R M
  exact ⟨P,n,hP,h,Submodule.finite_quotient_smul (P ^ n) Module.Finite.fg_top⟩


/-- Index the system by all finite-index submodules. -/
abbrev Reductions (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] :=
  {N : Submodule R M // Finite (M ⧸ N)}

instance reduction_nonempty (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] :
    Nonempty (Reductions R M) := ⟨⟨⊤,finite_top_quotient R M⟩⟩

omit [Algebra.FiniteType ℤ R] [Module.Finite R M] in
theorem finite_meet (N P : Reductions R M) :
    Finite (M ⧸ (N.val ⊓ P.val)) := by
  letI := N.property
  letI := P.property
  let f : (M ⧸ (N.val ⊓ P.val)) →ₗ[R] M ⧸ N.val :=
    (N.val ⊓ P.val).mapQ N.val LinearMap.id (by rw [Submodule.comap_id]; exact inf_le_left)
  let g : (M ⧸ (N.val ⊓ P.val)) →ₗ[R] M ⧸ P.val :=
    (N.val ⊓ P.val).mapQ P.val LinearMap.id (by rw [Submodule.comap_id]; exact inf_le_right)
  apply Finite.of_injective (fun x => (f x,g x))
  intro x y
  induction x using Submodule.Quotient.induction_on with
  | _ x =>
    induction y using Submodule.Quotient.induction_on with
    | _ y =>
      intro h
      exact (Submodule.Quotient.eq _).mpr
        ⟨(Submodule.Quotient.eq N.val).mp (congrArg Prod.fst h),
         (Submodule.Quotient.eq P.val).mp (congrArg Prod.snd h)⟩

/-- Separation, simultaneous for every element of any finite set via
`Separating.injectiveOn`. -/
theorem module_separating (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    [Algebra.FiniteType ℤ R] [Module.Finite R M] :
    Separating (fun N : Reductions R M => (N.val.mkQ : M → M ⧸ N.val)) := by
  constructor
  · intro x y h
    obtain ⟨P,n,_,hn,hf⟩ := survives_power (R := R) (x-y) (sub_ne_zero.mpr h)
    exact ⟨⟨_,hf⟩,fun he => hn ((Submodule.Quotient.eq _).mp he)⟩
  · intro N P
    refine ⟨⟨_,finite_meet N P⟩,fun x y he => ?_⟩
    have H := (Submodule.Quotient.eq (N.val ⊓ P.val)).mp he
    exact ⟨(Submodule.Quotient.eq _).mpr H.1,(Submodule.Quotient.eq _).mpr H.2⟩


end Dynamics.Joint

