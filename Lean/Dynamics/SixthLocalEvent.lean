import Dynamics.SixthPartnerEvent

/-! # Appearance events with varying cell laws and a simultaneous family of tests -/
open MeasureTheory ProbabilityTheory Filter
open scoped Classical InnerProductSpace ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation.Join

theorem measurableSet_lineEq_kernel {Q K : Type} [MeasurableSpace Q] [MeasurableSpace K]
    {ν : Kernel Q K} [IsMarkovKernel ν] {f g : Q → K → ℂ}
    (mf : Measurable (Function.uncurry f)) (uf : ∀ q x, ‖f q x‖ = 1) (mg : Measurable (Function.uncurry g)) :
    MeasurableSet {q | LineEq (ν q) (f q) (g q)} := by
  let z := fun q => ∫ x, ⟪f q x,g q x⟫_ℂ ∂ν q
  have mz : Measurable z := ((mf.inner mg).stronglyMeasurable.integral_kernel_prod_right' (κ := ν)).measurable
  let s := {p : Q × K | g p.1 p.2 = z p.1 * f p.1 p.2}
  have ms : MeasurableSet s :=
    measurableSet_eq_fun mg ((mz.comp measurable_fst).mul mf)
  have eq : {q | LineEq (ν q) (f q) (g q)} =
      {q | ‖z q‖ = 1} ∩ {q | ν q (Prod.mk q ⁻¹' sᶜ) = 0} := by
    ext q
    constructor
    · intro h
      obtain ⟨c,hc,ec⟩ := LineEq.symm h
      have ez : z q = c := by
        trans ∫ _ : K, c ∂ν q
        · apply integral_congr_ae
          filter_upwards [ec] with x hx
          rw [hx,RCLike.inner_apply,mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,uf]
          norm_num
        · simp
      refine ⟨(congrArg norm ez).trans hc,?_⟩
      change ∀ᵐ x ∂ν q, g q x = z q * f q x
      rw [ez]
      exact ec
    · rintro ⟨hz,he⟩
      exact LineEq.symm ⟨z q,hz,he⟩
  rw [eq]
  exact (measurableSet_eq_fun mz.norm measurable_const).inter
    ((Kernel.measurable_kernel_prodMk_left (κ := ν) ms.compl) (measurableSet_singleton 0))

variable {I K Q : Type} [Fintype I] [MeasurableSpace K] [MeasurableSpace Q]
  {ξ : Kernel Q (I → K)} [IsMarkovKernel ξ] {π : Measure Q}
  {η : I → Kernel Q K} [∀ i, IsMarkovKernel (η i)]

/-- All tests are compared to the same exact enumeration. In particular
the exceptional parameter set is independent of the test index. -/
theorem exists_local_events [StandardBorelSpace K] [StandardBorelSpace Q]
    {N : Type} {L : N → K → ℂ}
    (hk : 3 ≤ Fintype.card I) (reg : ∀ᵐ q ∂π, AllProper ξ η q)
    (ml : ∀ n, Measurable (L n)) (ul : ∀ n x, ‖L n x‖ = 1) :
    ∃ E : I → N → Set Q, (∀ i n, MeasurableSet (E i n)) ∧
      ∀ᵐ q ∂π, ∀ i n, q ∈ E i n ↔ Appears (ξ q) i (η i q) (L n) := by
  obtain ⟨W,mw,ex,cover⟩ := enumerate_exact hk reg
  let E (i : I) (n : N) := ⋃ k, {q | LineEq (η i q) (L n) (W k q i)}
  refine ⟨E,?_,?_⟩
  · intro i n
    exact MeasurableSet.iUnion fun k =>
      measurableSet_lineEq_kernel (ν := η i) (f := fun _ => L n) (g := fun q => W k q i)
        ((ml n).comp measurable_snd) (fun _ => ul n) (mw k i)
  · filter_upwards [cover] with q hq i n
    unfold E
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨k,e⟩
      exact ⟨_,ex q k,e⟩
    · rintro ⟨a,ha,ea⟩
      obtain ⟨k,ek⟩ := hq a ha
      exact ⟨k,ea.trans (ek i)⟩

end Dynamics.JointRotation.Join
