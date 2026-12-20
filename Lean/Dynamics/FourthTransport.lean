import Dynamics.NextParamPieces
import Dynamics.ThirdFibre

/-! # The event on actual layouts, §8.1

The doubled laws have only moving slots. The missing anchor is the zero
label. The support of the conditional product integral is measurable even
when the individual fibre groups carry no measurable structure.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset Topology
open scoped Classical ComplexConjugate InnerProductSpace
namespace Dynamics.JointRotation.Join
open Dynamics.Joint.Strip
open Dynamics.Joint.Strip.Labels

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000

variable {J Y : Type} [MeasurableSpace Y]

/-- Closure up to scalars and centering suffice to detect the identity.
The representatives need not multiply exactly. -/
theorem sum_zero_of_scalar_product [Fintype J] {L : Type} [AddCommGroup L]
    (m : Measure Y) (g : L → Y → ℂ)
    (one : ∀ᵐ y ∂m, g 0 y = 1)
    (mul : ∀ i k, ∃ z : ℂ, ∀ᵐ y ∂m, g i y * g k y = z * g (i + k) y)
    (center : ∀ i, i ≠ 0 → (∫ y, g i y ∂m) = 0)
    (l : J → L) (f : J → Y → ℂ)
    (scalar : ∀ j, ∃ z : ℂ, ∀ᵐ y ∂m, f j y = z * g (l j) y)
    (active : (∫ y, ∏ j, f j y ∂m) ≠ 0) :
    ∑ j, l j = 0 := by
  have prod (s : Finset J) : ∃ z : ℂ, ∀ᵐ y ∂m,
      ∏ j ∈ s, f j y = z * g (∑ j ∈ s, l j) y := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨1,?_⟩
      filter_upwards [one] with y hy
      simp only [prod_empty,sum_empty,hy,one_mul]
    | @insert j s hj ih =>
      obtain ⟨c,hc⟩ := scalar j
      obtain ⟨d,hd⟩ := ih
      obtain ⟨e,he⟩ := mul (l j) (∑ k ∈ s, l k)
      refine ⟨c*d*e,?_⟩
      filter_upwards [hc,hd,he] with y h₁ h₂ h₃
      rw [prod_insert hj,sum_insert hj,h₁,h₂,mul_mul_mul_comm,h₃,mul_assoc (c*d)]
  obtain ⟨z,hz⟩ := prod univ
  by_contra h
  apply active
  rw [integral_congr_ae hz, integral_const_mul,center _ h,mul_zero]

variable {U : Type} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
    {η : Measure Y} [IsProbabilityMeasure η] {κ : Kernel U Y} [IsMarkovKernel κ]

/-- A uniform layout estimate from the support of the conditional product.
There is no choice of measurable labels or of a threshold for the coefficients. -/
theorem conditional_product_bound [Fintype J] {A : Type}
    (decomp : η = κ ∘ₘ μ) (ψ : J → Y → ℂ) (hψ : ∀ j, BM (ψ j))
    (T : A → J → Y → Y) (hT : ∀ t j, Measurable (T t j)) :
    let H := fun t y => ∏ j, ψ j (T t j y)
    let E := fun t => {v | (∫ y, H t y ∂κ v) ≠ 0}
    (∀ t, MeasurableSet (E t)) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ t, ‖∫ y, H t y ∂η‖ ≤ C * μ.real (E t) := by
  intro H E
  choose B hB bnd using fun j => (hψ j).2
  let C := (∏ j, B j) + 1
  have hC : 0 < C := add_pos_of_nonneg_of_pos (prod_nonneg fun j _ => hB j) zero_lt_one
  have mh (t) : Measurable (H t) :=
    univ.measurable_prod fun j _ => (hψ j).1.comp (hT t j)
  have bh (t y) : ‖H t y‖ ≤ C := by
    rw [show H t y = ∏ j, ψ j (T t j y) from rfl,norm_prod]
    exact (prod_le_prod (fun _ _ => norm_nonneg _)
      (fun j _ => bnd j (T t j y))).trans (le_add_of_nonneg_right zero_le_one)
  have me (t) : MeasurableSet (E t) :=
    (measurableSet_eq_fun ((mh t).stronglyMeasurable.integral_kernel
      (κ := κ)).measurable measurable_const).compl
  refine ⟨me,C,hC,fun t => ?_⟩
  have int : Integrable (H t) η := BM.int ⟨mh t,C,hC.le,bh t⟩
  rw [fibre_integral decomp int]
  refine (norm_integral_le_of_norm_le ((integrable_const C).indicator (me t)) ?_).trans_eq ?_
  · filter_upwards with v
    by_cases hv : v ∈ E t
    · rw [Set.indicator_of_mem hv]
      simpa using norm_integral_le_of_norm_le_const (μ := κ v) (ae_of_all _ (bh t))
    · have hz : (∫ y, H t y ∂κ v) = 0 := not_ne_iff.mp hv
      rw [Set.indicator_of_not_mem hv,hz,norm_zero]
  rw [integral_indicator (me t),setIntegral_const,smul_eq_mul,mul_comm]

omit [IsProbabilityMeasure μ] [IsMarkovKernel κ] in
/-- Restrict a fibrewise conull set to one invariant under all the
given displacements. The inverse maps on the total space need not be
the chosen maps at the opposite displacements. -/
theorem invariant_fibre_core (T : ℤ → U → U) (R : ℤ → Y ≃ᵐ Y)
    (pres : ∀ n, MeasurePreserving (T n) μ μ) (inv : ∀ n v, T (-n) (T n v) = v)
    (fib : ∀ᵐ v ∂μ, ∀ n, MeasurePreserving (R n) (κ v) (κ (T n v)))
    (E : U → Set Y) (me : ∀ v, MeasurableSet (E v))
    (full : ∀ᵐ v ∂μ, ∀ᵐ y ∂κ v, y ∈ E v) :
    ∃ G : U → Set Y, (∀ v, MeasurableSet (G v)) ∧
      (∀ᵐ v ∂μ, ∀ᵐ y ∂κ v, y ∈ G v) ∧ (∀ v, G v ⊆ E v) ∧
      ∀ v n y, R n y ∈ G (T n v) ↔ y ∈ G v := by
  let W : ℕ → U → Set Y := Nat.rec (motive := fun _ => U → Set Y) E
    (fun _ F v => (⋂ n, R n ⁻¹' F (T n v)) ∩ (⋂ n, (R n).symm ⁻¹' F (T (-n) v)))
  have step (k v y) : y ∈ W (k+1) v ↔
      (∀ n, R n y ∈ W k (T n v)) ∧ (∀ n, (R n).symm y ∈ W k (T (-n) v)) := by
    change y ∈ ((⋂ n, R n ⁻¹' W k (T n v)) ∩ (⋂ n, (R n).symm ⁻¹' W k (T (-n) v))) ↔ _
    simp only [Set.mem_inter_iff,Set.mem_iInter,Set.mem_preimage]
  have mw (k v) : MeasurableSet (W k v) := by
    induction k generalizing v with
    | zero => exact me v
    | succ k ih =>
      exact (MeasurableSet.iInter fun n => (R n).measurable (ih (T n v))).inter
        (MeasurableSet.iInter fun n => (R n).symm.measurable (ih (T (-n) v)))
  have good (k) : ∀ᵐ v ∂μ, ∀ᵐ y ∂κ v, y ∈ W k v := by
    induction k with
    | zero => exact full
    | succ k ih =>
      have fwd (n) : ∀ᵐ v ∂μ, ∀ᵐ y ∂κ v, R n y ∈ W k (T n v) := by
        filter_upwards [fib,(pres n).quasiMeasurePreserving.ae ih] with v hf hv
        exact (hf n).quasiMeasurePreserving.ae hv
      have bwd (n) : ∀ᵐ v ∂μ, ∀ᵐ y ∂κ v, (R n).symm y ∈ W k (T (-n) v) := by
        filter_upwards [(pres (-n)).quasiMeasurePreserving.ae (fib.and ih)] with v hv
        have h := hv.1 n
        rw [show T n (T (-n) v) = v by simpa using inv (-n) v] at h
        exact (MeasurePreserving.symm (R n) h).quasiMeasurePreserving.ae hv.2
      filter_upwards [ae_all_iff.mpr fwd,ae_all_iff.mpr bwd] with v hf hb
      filter_upwards [ae_all_iff.mpr hf,ae_all_iff.mpr hb] with y hy hz
      exact (step k v y).mpr ⟨hy,hz⟩
  refine ⟨fun v => ⋂ k, W k v,fun v => MeasurableSet.iInter fun k => mw k v,
    ?_,fun v _ hy => Set.mem_iInter.mp hy 0,fun v n y => ?_⟩
  · filter_upwards [ae_all_iff.mpr good] with v hv
    filter_upwards [ae_all_iff.mpr hv] with y hy
    exact Set.mem_iInter.mpr hy
  constructor
  · intro hy
    refine Set.mem_iInter.mpr fun k => ?_
    have h : (R n).symm (R n y) ∈ W k (T (-n) (T n v)) :=
      ((step k _ _).mp (Set.mem_iInter.mp hy (k+1))).2 n
    simpa only [inv,MeasurableEquiv.symm_apply_apply] using h
  · intro hy
    exact Set.mem_iInter.mpr fun k => ((step k _ _).mp (Set.mem_iInter.mp hy (k+1))).1 n

/-- Single-slot transport data. The selected line need only be specified
on the support of its coefficient. No hypotheses involve simultaneous
layouts or sums of labels. -/
structure FibreTransport (D : Setting J U) (μ : Measure U)
    (κ : Kernel U Y) (u : Y → U) (χ f : J → Y → ℂ) (R : J → ℤ → Y ≃ᵐ Y) where
  read : ∀ᵐ v ∂μ, ∀ᵐ y ∂κ v, u y = v
  rep : ∀ v, D.I v → Y → ℂ
  pick : J → ∀ v, D.I v
  meas : ∀ v l, Measurable (rep v l)
  bnd : ∀ v l y, ‖rep v l y‖ ≤ 1
  unit : ∀ᵐ v ∂μ, ∀ᵐ y ∂κ v, rep v 0 y = 1
  mul : ∀ᵐ v ∂μ, ∀ i k, ∃ z : ℂ, ∀ᵐ y ∂κ v,
    rep v i y * rep v k y = z * rep v (i+k) y
  center : ∀ᵐ v ∂μ, ∀ i, i ≠ 0 → (∫ y, rep v i y ∂κ v) = 0
  zero : ∀ j y, R j 0 y = y
  selected : ∀ᵐ v ∂μ, ∀ j, lineCoefficient κ (χ j) (f j) v ≠ 0 →
    D.b j v = D.name v (pick j v) ∧
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ᵐ y ∂κ v, χ j y = c * rep v (pick j v) y
  move : ∀ᵐ v ∂μ, ∀ j n, MeasurePreserving (R j n) (κ v) (κ (D.T j n v)) ∧
    ∃ a : D.I v ≃+ D.I (D.T j n v), ∀ l,
      D.name (D.T j n v) (a l) = D.S j n +ᵥ D.name v l ∧
      ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ᵐ y ∂κ v, rep (D.T j n v) (a l) (R j n y) = c * rep v l y

namespace FibreTransport

variable {D : Setting J U} {u : Y → U} {χ f : J → Y → ℂ} {R : J → ℤ → Y ≃ᵐ Y}
    (d : FibreTransport D μ κ u χ f R)

include d

omit [IsProbabilityMeasure μ] [IsMarkovKernel κ] in
theorem shift :
    ∀ᵐ v ∂μ, ∀ j n, Carries (D.name v) (D.name (D.T j n v)) (D.S j n) := by
  filter_upwards [d.move] with v hv j n
  obtain ⟨a,ha⟩ := (hv j n).2
  exact ⟨a,fun l => (ha l).1⟩

omit [IsProbabilityMeasure μ] [IsMarkovKernel κ] in
/-- The pullback label uses the inverse of the forward label isomorphism.
Its scalar absorbs both the phase of transport and the phase of selection. -/
theorem pullback (pres : ∀ j n, MeasurePreserving (D.T j n) μ μ)
    (j : J) (n : ℤ) :
    ∀ᵐ v ∂μ, let w := D.T j n v
      let c := lineCoefficient κ (χ j) (f j) w
      (c = 0 → ∀ᵐ y ∂κ v, lineProjection κ u (χ j) (f j) (R j n y) = 0) ∧
      (c ≠ 0 → ∃ l : D.I v, D.S j n +ᵥ D.name v l = D.b j w ∧
        ∃ z : ℂ, ∀ᵐ y ∂κ v, lineProjection κ u (χ j) (f j) (R j n y) = z * d.rep v l y) := by
  filter_upwards [d.move,(pres j n).quasiMeasurePreserving.ae (d.read.and d.selected)]
    with v hm he
  obtain ⟨mp,a,ha⟩ := hm j n
  have hu := mp.quasiMeasurePreserving.ae he.1
  constructor
  · intro hz
    filter_upwards [hu] with y hy
    rw [lineProjection,hy,hz,zero_mul]
  · intro hn
    obtain ⟨hb,c,_,hc⟩ := he.2 j hn
    let l := a.symm (d.pick j (D.T j n v))
    obtain ⟨hl,z,_,hz⟩ := ha l
    rw [show a l = d.pick j (D.T j n v) from a.apply_symm_apply _] at hl hz
    refine ⟨l,hl.symm.trans hb.symm,
      lineCoefficient κ (χ j) (f j) (D.T j n v) * (c*z),?_⟩
    filter_upwards [hu,mp.quasiMeasurePreserving.ae hc,hz] with y hy hχ hz'
    rw [lineProjection,hy,hχ,hz',← mul_assoc c,← mul_assoc]

omit [IsProbabilityMeasure μ] [IsMarkovKernel κ] in
/-- On the support of the conditional integral every coefficient survives
and the transported labels give the required relation. -/
theorem event [Fintype J] (pres : ∀ j n, MeasurePreserving (D.T j n) μ μ)
    (t : J → ℤ) :
    ∀ᵐ v ∂μ,
      (∫ y, ∏ j, lineProjection κ u (χ j) (f j) (R j (t j) y) ∂κ v) ≠ 0 →
      (∀ j, lineCoefficient κ (χ j) (f j) (D.T j (t j) v) ≠ 0) ∧
      ∃ l : J → D.I v, (∀ j, D.S j (t j) +ᵥ D.name v (l j) = D.b j (D.T j (t j) v)) ∧
        ∑ j, l j = 0 := by
  filter_upwards [d.unit,d.mul,d.center,ae_all_iff.mpr fun j => d.pullback pres j (t j)]
    with v ho hm hc hp hn
  have active (j) : lineCoefficient κ (χ j) (f j) (D.T j (t j) v) ≠ 0 := by
    intro hz
    apply hn
    apply integral_eq_zero_of_ae
    filter_upwards [(hp j).1 hz] with y hy
    exact prod_eq_zero (mem_univ j) hy
  choose l hl hs using fun j => (hp j).2 (active j)
  exact ⟨active,l,hl,sum_zero_of_scalar_product (κ v) (d.rep v) ho hm hc l
    (fun j y => lineProjection κ u (χ j) (f j) (R j (t j) y)) hs hn⟩

omit [IsProbabilityMeasure μ] [IsMarkovKernel κ] in
/-- The magnitude used by the marked return argument is already the
absolute coefficient of the original projection. -/
theorem coefficient (j : J) :
    ∀ᵐ v ∂μ, ‖lineCoefficient κ (χ j) (f j) v‖ ≤
      ‖∫ y, f j (R j 0 y) * conj (d.rep v (d.pick j v) y) ∂κ v‖ := by
  filter_upwards [d.selected] with v hv
  by_cases hn : lineCoefficient κ (χ j) (f j) v = 0
  · rw [hn,norm_zero]
    exact norm_nonneg _
  obtain ⟨_,c,hc,h⟩ := hv j hn
  have eq : lineCoefficient κ (χ j) (f j) v =
      conj c * (∫ y, f j (R j 0 y) * conj (d.rep v (d.pick j v) y) ∂κ v) := by
    rw [lineCoefficient,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [h] with y hy
    rw [d.zero,hy,RCLike.inner_apply,map_mul,mul_left_comm]
  rw [eq,norm_mul,Complex.norm_conj,hc,one_mul]

omit [IsProbabilityMeasure μ] [IsMarkovKernel κ] in
/-- The marked orbit lemma uses pointwise phase equations. Countability
allows simultaneous removal of the exceptional sets in each fibre. -/
theorem representatives (j : J)
    (pres : ∀ n, MeasurePreserving (D.T j n) μ μ)
    (inv : ∀ n v, D.T j (-n) (D.T j n v) = v)
    (a : ∀ v, ℕ → D.I v) (sur : ∀ v, Function.Surjective (a v)) :
    ∃ g : ∀ v, D.I v → Y → ℂ,
      (∀ v l, Measurable (g v l)) ∧ (∀ v l y, ‖g v l y‖ ≤ 1) ∧
      (∀ᵐ v ∂μ, ∀ l, ∀ᵐ y ∂κ v, g v l y = conj (d.rep v l y)) ∧
      ∀ᵐ v ∂μ, ∀ n, ∃ b : D.I v ≃+ D.I (D.T j n v), ∀ l,
        D.name (D.T j n v) (b l) = D.S j n +ᵥ D.name v l ∧
        ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ y, g (D.T j n v) (b l) (R j n y) = c * g v l y := by
  let ok := fun v (E : Set Y) => MeasurableSet E ∧ (∀ᵐ y ∂κ v, y ∈ E) ∧
    ∀ n, ∃ b : D.I v ≃+ D.I (D.T j n v), ∀ l,
      D.name (D.T j n v) (b l) = D.S j n +ᵥ D.name v l ∧
      ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ y ∈ E, d.rep (D.T j n v) (b l) (R j n y) = c * d.rep v l y
  have good : ∀ᵐ v ∂μ, ∃ E, ok v E := by
    filter_upwards [d.move] with v hv
    choose b hb using fun n => (hv j n).2
    choose c hc he using fun n l => (hb n l).2
    have all : ∀ᵐ y ∂κ v, ∀ (n : ℤ) (k : ℕ),
        d.rep (D.T j n v) (b n (a v k)) (R j n y) = c n (a v k) * d.rep v (a v k) y :=
      ae_all_iff.mpr fun n => ae_all_iff.mpr fun k => he n (a v k)
    obtain ⟨N,sub,mN,hN⟩ := exists_measurable_superset_of_null (ae_iff.mp all)
    refine ⟨Nᶜ,mN.compl,?_,fun n => ⟨b n,fun l =>
      ⟨(hb n l).1,c n l,hc n l,fun y hy => ?_⟩⟩⟩
    · simpa only [ae_iff,Set.mem_compl_iff,not_not,Set.setOf_mem_eq] using hN
    obtain ⟨k,rfl⟩ := sur v l
    exact (not_not.mp (mt (@sub y) hy)) n k
  let E := fun v => if h : ∃ E, ok v E then h.choose else Set.univ
  have mE (v) : MeasurableSet (E v) := by
    unfold E
    split
    · rename_i h
      exact h.choose_spec.1
    · exact MeasurableSet.univ
  have he : ∀ᵐ v ∂μ, ok v (E v) := by
    filter_upwards [good] with v hv
    simpa only [E,dif_pos hv] using hv.choose_spec
  obtain ⟨G,mG,full,sub,stable⟩ := invariant_fibre_core (κ := κ) (D.T j) (R j) pres inv
    (d.move.mono fun _ hv n => (hv j n).1) E mE (he.mono fun _ hv => hv.2.1)
  let g := fun v (l : D.I v) => (G v).indicator (fun y => conj (d.rep v l y))
  refine ⟨g,fun v l => (Complex.conjCLE.continuous.measurable.comp
    (d.meas v l)).indicator (mG v),?_,?_,?_⟩
  · intro v l y
    by_cases hy : y ∈ G v
    · simpa only [g,Set.indicator_of_mem hy,Complex.norm_conj] using d.bnd v l y
    · simp [g,hy]
  · filter_upwards [full] with v hv l
    filter_upwards [hv] with y hy
    exact Set.indicator_of_mem hy _
  · filter_upwards [he] with v hv n
    obtain ⟨b,hb⟩ := hv.2.2 n
    refine ⟨b,fun l => ?_⟩
    obtain ⟨hl,z,hz,eq⟩ := hb l
    refine ⟨hl,conj z,by rw [Complex.norm_conj,hz],fun y => ?_⟩
    by_cases hy : y ∈ G v
    · simp only [g,Set.indicator_of_mem hy,Set.indicator_of_mem ((stable v n y).mpr hy),
        eq y (sub v hy),map_mul]
    · simp only [g,Set.indicator_of_not_mem hy,
        Set.indicator_of_not_mem (mt (stable v n y).mp hy),mul_zero]

end FibreTransport

variable {ι Ω V Γ : Type} [Fintype J] (D : Setting J U) [SecondCountableTopology D.H]
    [MeasurableSpace Ω] [MeasurableSpace V] [StandardBorelSpace Ω]
    [StandardBorelSpace U] [StandardBorelSpace V]
    {ρ : Measure Ω} [IsProbabilityMeasure ρ] {ν : Measure V}
    [AddCommGroup Γ] [Countable Γ] [MeasurableSpace Γ] [AddAction Γ U]
    [MeasurableVAdd Γ U] [ErgodicVAdd Γ U μ]

/-- Countable pieces for a tuple of the line projections used in
`FibreResponse.retained`. The same signed transports supply both the
layout relation and movement on the marked relative square. The event,
uniform bound, marked function and anchor are constructed here. -/
theorem pieces_of_fibre_transport (e : J ↪ ι ⊕ ι)
    (u : Y → U) (hu : Measurable u) (decomp : η = κ ∘ₘ μ)
    (χ f : J → Y → ℂ) (hχ : ∀ j, BM (χ j)) (hf : ∀ j, BM (f j))
    (R : J → ℤ → Y ≃ᵐ Y) (d : FibreTransport D μ κ u χ f R)
    (sq : ∀ᵐ v ∂μ, ∀ᵐ z ∂(κ v).prod (κ v),
      Tendsto (fun n => square (fun m : ℕ => fun y => f D.i (R D.i m y)) n z) atTop (𝓝 0))
    (B : Γ → D.Q)
    (acts : ∀ g, ∀ᵐ u ∂μ, Carries (D.name u) (D.name (g +ᵥ u)) (B g))
    (T : J → Equiv.Perm U) (pres : ∀ j, JointRotation.Pres μ (T j))
    (ident : ∀ j n, D.T j n = ⇑((T j)^n))
    (commute : ∀ j t (g : Γ) u, D.T j t (g +ᵥ u) = g +ᵥ D.T j t u)
    (coord : ∀ᵐ u ∂μ, ∃ h : D.H → ℝ, Continuous h ∧ (∀ a, 0 < h (D.name u a)) ∧
      Summable (fun a => (h (D.name u a)) ^ 2))
    (x : Ω → U) (y : Ω → V) (mx : Measurable x) (my : Measurable y)
    (ac : ρ.map (fun ω => (y ω,x ω)) ≪ ν.prod μ)
    {L : V → Type} [∀ v, AddCommGroup (L v)] (w : ∀ v, L v → D.H) (p : Ω → D.Q)
    (mp : ∀ (c : D.H) (q : D.Q), Measurable (fun ω => dist (p ω +ᵥ c) (q +ᵥ c)))
    {A : Set Ω} (mA : MeasurableSet A) (pA : 0 < ρ A)
    (carr : ∀ᵐ ω ∂ρ, ω ∈ A → Carries (D.name (x ω)) (w (y ω)) (p ω))
    (a : ∀ u, ℕ → D.I u) (sur : ∀ u, Function.Surjective (a u))
    (near : ∀ j c, Measurable (fun u => dist (D.b j u) c))
    (meas : ∀ j n, Measurable (fun u => dist (D.name u (a u n)) (D.b j u)))
    : CountablePieces (fun t => ∫ y, ∏ j,
        lineProjection κ u (χ j) (f j) (R j (readSlots e t j) y) ∂η) := by
  let ψ := fun j => lineProjection κ u (χ j) (f j)
  let S := fun t j => ⇑(R j (readSlots e t j))
  let H := fun t => ∫ y, ∏ j, ψ j (S t j y) ∂η
  let E := fun t => {v | (∫ y, ∏ j, ψ j (S t j y) ∂κ v) ≠ 0}
  obtain ⟨mE,C,hC,bound⟩ := conditional_product_bound decomp ψ
    (fun j => bounded_lineProjection hu (hχ j) (hf j)) S (fun t j => (R j _).measurable)
  let c := lineCoefficient κ (χ D.i) (f D.i)
  let D' : Setting J U := {D with f := fun v => ‖c v‖, anchor := fun v => D.name v 0}
  have bc : BM c := bounded_lineCoefficient (hχ D.i) (hf D.i)
  obtain ⟨N,_,hc⟩ := bc.2
  obtain ⟨mf,M,hM,bf⟩ := hf D.i
  let F := fun (_ : U) (n : ℕ) (y : Y) => f D.i (R D.i n y)
  have keep (j n) : MeasurePreserving (D.T j n) μ μ := by
    rw [ident]
    exact pres j n
  have inv (n : ℤ) (v : U) : D.T D.i (-n) (D.T D.i n v) = v := by
    rw [ident,ident,zpow_neg,Equiv.Perm.inv_apply_self]
  obtain ⟨g,mg,bg,hg,move⟩ := d.representatives D.i (keep D.i) inv a sur
  refine pieces_of_coupling D' e H E mE C hC bound B acts T pres ident commute coord
    d.shift x y mx my ac w p mp mA pA carr a sur near meas bc.1.norm (fun _ => norm_nonneg _)
    (max M N) (fun v => (hc v).trans (le_max_right _ _)) (d.pick D.i) ?_
    (fun v => κ v) F g (hM.trans (le_max_left _ _))
    (fun _ n => mf.comp (R D.i n).measurable)
    (fun _ _ _ => (bf _).trans (le_max_left _ _))
    mg bg sq ?_ ?_ ?_
  · filter_upwards [d.selected] with v hv hn
    exact (hv D.i (norm_pos_iff.mp hn)).1
  · filter_upwards [hg,d.coefficient D.i] with v hv h
    refine h.trans_eq (congrArg norm (integral_congr_ae ?_))
    filter_upwards [hv (d.pick D.i v)] with y hy
    simp only [F,hy,Nat.cast_zero]
  · filter_upwards [d.move,move] with v hv he n
    obtain ⟨b,hb⟩ := he n
    refine ⟨b,R D.i n,(hv D.i n).1,fun y => ?_,hb⟩
    simp only [F,Nat.cast_zero,d.zero]
  · intro t
    filter_upwards [d.event keep (readSlots e t)] with v hv he
    obtain ⟨active,l,hl,zero⟩ := hv he
    exact ⟨norm_pos_iff.mpr (active D.i),0,l,rfl,hl,(zero_add _).trans zero⟩

end Dynamics.JointRotation.Join
