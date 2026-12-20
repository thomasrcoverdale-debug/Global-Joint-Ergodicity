import Dynamics.NextMean

/-! The three tests from Theorem B. Weak convergence uses the whole
Hilbert space of test vectors. Frequencies are actual L² eigenvalues. -/
open MeasureTheory Filter Topology Finset
open scoped Classical InnerProductSpace
noncomputable section
namespace Dynamics.JointRotation.Convergence
variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {U : ι → Equiv.Perm X} {f : ι → X → ℂ} {ls : ℕ → Times ι → ℂ}
  {ρ : ℕ → Times ι → ℝ} {C : ℝ}

def hasFreq (μ : Measure X) (T : Equiv.Perm X) (z : Circle) :=
  ∃ v : Lp ℂ 2 μ, v ≠ 0 ∧ ∀ᵐ x ∂μ, v (T x) = (z:ℂ) * v x

def coeff (l : Times ι → ℂ) (z : ι → Circle) := ∑' m, l m * phase z m

def FourierTest (μ : Measure X) (U : ι → Equiv.Perm X) (ls : ℕ → Times ι → ℂ) : Prop :=
  ∀ z : ι → Circle, (∀ i, hasFreq μ (U i) (z i)) →
    ∃ c : ℂ, Tendsto (fun n => coeff (ls n) z) atTop (𝓝 c)

def NormLimit (μ : Measure X) (U : ι → Equiv.Perm X) (ls : ℕ → Times ι → ℂ)
    (f : ι → X → ℂ) : Prop :=
  ∃ v : Lp ℂ 2 μ, Tendsto (fun n => avg μ U f (ls n)) atTop (𝓝 v)

def StrongTest (μ : Measure X) (U : ι → Equiv.Perm X) (ls : ℕ → Times ι → ℂ) : Prop :=
  ∀ f : ι → X → ℂ, (∀ i, BM (f i)) → NormLimit μ U ls f

def WeakTest (μ : Measure X) (U : ι → Equiv.Perm X) (ls : ℕ → Times ι → ℂ) : Prop :=
  ∀ f : ι → X → ℂ, (∀ i, BM (f i)) → ∃ v : Lp ℂ 2 μ, ∀ w : Lp ℂ 2 μ,
    Tendsto (fun n => ⟪w, avg μ U f (ls n)⟫_ℂ) atTop (𝓝 ⟪w,v⟫_ℂ)

omit [IsProbabilityMeasure μ] in
theorem StrongTest.weak (hs : StrongTest μ U ls) : WeakTest μ U ls := by
  intro f hf
  obtain ⟨v,hv⟩ := hs f hf
  exact ⟨v, fun _ => tendsto_const_nhds.inner hv⟩

omit [Fintype ι] [IsProbabilityMeasure μ] in
theorem of_eigen_ae {V : Equiv.Perm X} {z : Circle} {v : Lp ℂ 2 μ} {g : X → ℂ}
    (ht : Pres μ V) (hn : v ≠ 0) (hv : ⇑v =ᵐ[μ] g)
    (hz : ∀ᵐ x ∂μ, g (V x) = (z:ℂ) * g x) : hasFreq μ V z := by
  refine ⟨v,hn,?_⟩
  have hp : MeasurePreserving V μ μ := by simpa using ht 1
  filter_upwards [hv,hp.quasiMeasurePreserving.tendsto_ae.eventually hv,hz] with x ha hb hc
  exact hb.trans (hc.trans (congrArg ((z:ℂ) * ·) ha.symm))

omit [Fintype ι] in
theorem unit_frequency {V : Equiv.Perm X} (ht : Pres μ V) : hasFreq μ V 1 := by
  let g : X → ℂ := fun _ => 1
  have h : BM g := ⟨measurable_const,1,zero_le_one,fun _ => norm_one.le⟩
  have hn : element μ g ≠ 0 := by
    have e := square_norm (element_ae (μ := μ) h)
    intro he
    simp [he,g] at e
  exact of_eigen_ae ht hn (element_ae h) (by simp [g])

omit [Fintype ι] in
theorem actual {V : Equiv.Perm X} {g : X → ℂ} (ht : Pres μ V) (h : Eigen μ V g) :
    ∃ z, hasFreq μ V z ∧ ∀ n : ℤ, ∀ᵐ x ∂μ, g ((V^n) x) = (z:ℂ)^n * g x := by
  have hg := element_ae (μ := μ) h.1
  by_cases hn : element μ g = 0
  · have hz : g =ᵐ[μ] fun _ => 0 := by
      rw [hn] at hg
      exact hg.symm.trans (Lp.coeFn_zero ℂ 2 μ)
    refine ⟨1,unit_frequency ht,fun n => ?_⟩
    filter_upwards [hz,(ht n).quasiMeasurePreserving.tendsto_ae.eventually hz] with x hx hy
    simp only [hx,hy,mul_zero]
  obtain ⟨z,hz⟩ := h.2
  exact ⟨z,of_eigen_ae ht hn hg (by simpa using hz 1),hz⟩

omit [IsProbabilityMeasure μ] in
theorem prod_bm (hf : ∀ i, BM (f i)) : BM (fun x => ∏ i, f i x) := by
  choose B hb hB using fun j => (hf j).2
  refine ⟨univ.measurable_prod (fun i _ => (hf i).1),∏ i, B i,prod_nonneg fun i _ => hb i,?_⟩
  intro x
  rw [norm_prod]
  exact prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => hB j x)

theorem avg_eigen {l : Times ι → ℂ} {q : Times ι → ℝ}
    (d : Dom q C l) (hu : ∀ j, Pres μ (U j)) (hf : ∀ i, BM (f i))
    {z : ι → Circle}
    (hz : ∀ i, ∀ n : ℤ, ∀ᵐ x ∂μ, f i ((U i ^ n) x) = (z i : ℂ)^n * f i x) :
    avg μ U f l = coeff l z • element μ (fun x => ∏ i, f i x) := by
  apply Lp.ext
  filter_upwards [d.rep hu hf,Lp.coeFn_smul (coeff l z) (element μ (fun x => ∏ i, f i x)),
    element_ae (μ := μ) (prod_bm hf),
    ae_all_iff.mpr (fun i => ae_all_iff.mpr (hz i))] with x hx hs he hw
  rw [hx,hs,Pi.smul_apply,he,smul_eq_mul,raw,coeff,← tsum_mul_right]
  apply tsum_congr
  intro m
  simp only [tensor,hw,prod_mul_distrib,phase,mul_assoc]

theorem FourierTest.eigen (test : FourierTest μ U ls)
    (d : ∀ n, Dom (ρ n) C (ls n)) (hu : ∀ j, Pres μ (U j))
    (hf : ∀ i, Eigen μ (U i) (f i)) : NormLimit μ U ls f := by
  choose z hz he using fun i => actual (hu i) (hf i)
  obtain ⟨c,hc⟩ := test z hz
  refine ⟨c • element μ (fun x => ∏ i, f i x),?_⟩
  simp_rw [fun n => avg_eigen (d n) hu (fun i => (hf i).1) he]
  exact hc.smul tendsto_const_nhds

end Dynamics.JointRotation.Convergence
