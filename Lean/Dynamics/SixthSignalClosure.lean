import Dynamics.SixthSignalTest
open Filter TopologicalSpace MeasureTheory ProbabilityTheory Finset ContinuousLinearMap
open scoped Classical InnerProduct InnerProductSpace ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation.Join.SignalTest
open Plane Plane.Shared
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1500000

variable {I J B Q U K Y : Type} [Fintype I] [MeasurableSpace Y]
    {ρ : Measure (I → Y)} {m : Measure Y} [IsProbabilityMeasure m] {i : I}

def FullRegression (ρ : Measure (I → Y)) (m : Measure Y) (i : I) : Prop :=
  ∃ h : MeasurePreserving (fun y : I → Y => y i) ρ m,
    ∀ (w : Lp ℂ 2 ρ) (H : (I → Y) → ℂ), BM H → ⇑w =ᵐ[ρ] H →
      (∀ y z, (∀ j, j ≠ i → y j = z j) → H y = H z) →
      ((pull h)†) w ∈ lineSpan (slotExact ρ m i)

omit [IsProbabilityMeasure m] in
theorem exact_to_slot {a : I → Y → ℂ} (ha : ExactProduct ρ a) {v : Lp ℂ 2 m}
    (hv : ⇑v =ᵐ[m] a i) : v ∈ slotExact ρ m i := by
  obtain ⟨ma,ua,c,hc,ec⟩ := ha
  refine ⟨a i,hv,ma i,ua i,fun j x => conj (a j.val x),c,
    fun j => Complex.conjCLE.continuous.measurable.comp (ma j.val),fun j x => ?_,hc,?_⟩
  · rw [RCLike.norm_conj,ua]
  filter_upwards [ec] with y hy
  let z := ∏ j ∈ univ.erase i, a j (y j)
  have hz : ‖z‖ = 1 := by simp [z,norm_prod,ua]
  have rem : (∏ j : {j : I // j ≠ i}, conj (a j.val (y j.val))) = conj z := by
    unfold z
    rw [prod_subtype (p := fun j => j ≠ i) _ (by simp), map_prod]
  rw [← mul_prod_erase _ _ (mem_univ i)] at hy
  change a i (y i) * z = c at hy
  rw [rem,← hy,mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]
  simp

theorem regressions [MeasurableSpace Q] [StandardBorelSpace Q] [StandardBorelSpace Y]
    [Nonempty Y] [MeasurableSpace U] {π : Measure Q} {ν : Measure U}
    {ξ : Kernel Q (I → Y)} [IsMarkovKernel ξ] {η : I → Kernel Q Y}
    [∀ i, IsMarkovKernel (η i)] (hk : 3 ≤ Fintype.card I) (j : I)
    (reg : ∀ᵐ q ∂π, AllProper ξ η q) {r : Kernel U Q} (mix : π = r ∘ₘ ν)
    (lists : ∀ᵐ t ∂ν, ∀ᵐ q ∂r t, ∀ v, slotActive (ξ q) (η j q) j v = v →
      v ∈ lineSpan (slotExact (ξ q) (η j q) j)) :
    ∀ᵐ q ∂π, FullRegression (ξ q) (η j q) j := by
  obtain ⟨G,mG,eG,cover⟩ := enumerate_exact hk reg
  have hg (q) (n) : BM (G n q j) :=
    ⟨(eG q n).1 j,1,zero_le_one,fun x => ((eG q n).2.1 j x).le⟩
  let F (q) (n) := (bounded_memLp_two (ρ := η j q) (hg q n)).toLp _
  have eF (q) (n) : ⇑(F q n) =ᵐ[η j q] G n q j := (bounded_memLp_two (hg q n)).coeFn_toLp
  have tests : ∀ᵐ q ∂π, CompleteTests (ξ q) (η j q) j (fun n => G n q j) (hg q) := by
    apply assemble _ (fun n => mG n j) _ mix (reg.mono fun _ h => h.1 j)
    filter_upwards [lists,fibre_transfer mix reg,fibre_transfer mix cover] with t lt ht ct
    filter_upwards [lt,ht,ct] with q l h c
    refine ⟨h.1 j,?_⟩
    intro w H _ ew ind
    have fix := slotActive_regression (h.1 j) w ⟨H,ew,ind⟩
    have le : Submodule.span ℂ (slotExact (ξ q) (η j q) j) ≤
        Submodule.span ℂ (Set.range (F q)) := by
      apply Submodule.span_le.mpr
      intro v hv
      obtain ⟨a,ha,eq⟩ := slotExact_product hv
      obtain ⟨n,hn⟩ := c a ha
      obtain ⟨z,_,ez⟩ := hn j
      have ev : v = z • F q n := by
        apply Lp.ext
        filter_upwards [eq,ez,eF q n,Lp.coeFn_smul z (F q n)] with y hy hz he hs
        rw [hy,hz,hs,Pi.smul_apply,smul_eq_mul,he]
      rw [ev]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,rfl⟩)
    exact Submodule.orthogonal_orthogonal_monotone le (l _ fix)
  filter_upwards [tests] with q hq
  obtain ⟨h,full⟩ := hq
  refine ⟨h,fun w H hH ew ind => ?_⟩
  have le : Submodule.span ℂ (Set.range (F q)) ≤
      Submodule.span ℂ (slotExact (ξ q) (η j q) j) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n,rfl⟩
    exact Submodule.subset_span (exact_to_slot (eG q n) (eF q n))
  exact Submodule.orthogonal_orthogonal_monotone le (full _ _ hH ew ind)

end Dynamics.JointRotation.Join.SignalTest
