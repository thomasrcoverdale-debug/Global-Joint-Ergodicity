import Dynamics.AdvanceSquareRegression
import Dynamics.PlaneLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Dynamics.AdvanceMarkedProfiles

-- Source module Dynamics.AdvanceSquarePairs
section
/-!
# From one shared label to independent diagonal parameters

Conditional draws of the two parameter lists at the diagonal are independent
over the common local parameter. A conull set of good squares supplies a
witness for almost every such pair, including for nonmeasurable properties
of the chosen witnesses.
-/
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

noncomputable section
namespace Dynamics.JointRotation.Plane.Shared

variable {Ω B Q U J : Type} [Fintype J] [MeasurableSpace B] [MeasurableSpace Q]
  [MeasurableSpace U] {R S : MeasurableSpace Ω} [m : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ρ : Measure B} [IsProbabilityMeasure ρ]
  {k : Kernel (B × U) Q} [IsMarkovKernel k]

section Marginal

/-- The one-column marginal can be averaged over labels. -/
def mixed (ρ : Measure B) [IsProbabilityMeasure ρ] (k : Kernel (B × U) Q) :
    Kernel U Q where
  toFun u := ρ.bind (fun b => k (b,u))
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro t ht
    have h (u : U) : (ρ.bind (fun b => k (b,u))) t = ∫⁻ b, k (b,u) t ∂ρ :=
      Measure.bind_apply ht (k.measurable.comp (measurable_id.prodMk measurable_const)).aemeasurable
    simp_rw [h]
    exact Measurable.lintegral_prod_right ((k.measurable_coe ht).comp measurable_swap)

theorem mixed_apply (ρ : Measure B) [IsProbabilityMeasure ρ]
    (k : Kernel (B × U) Q) (u : U) {t : Set Q} (ht : MeasurableSet t) :
    mixed ρ k u t = ∫⁻ b, k (b,u) t ∂ρ :=
  Measure.bind_apply ht (k.measurable.comp (measurable_id.prodMk measurable_const)).aemeasurable

instance (ρ : Measure B) [IsProbabilityMeasure ρ] (k : Kernel (B × U) Q)
    [IsMarkovKernel k] : IsMarkovKernel (mixed ρ k) where
  isProbabilityMeasure u := by
    rw [isProbabilityMeasure_iff, mixed_apply ρ k u MeasurableSet.univ]
    simp

theorem draw_one (ρ : Measure B) [IsProbabilityMeasure ρ] (k : Kernel (B × U) Q)
    [IsMarkovKernel k] (u : J → U) (j : J) {t : Set Q} (ht : MeasurableSet t) :
    draw ρ k u ((fun p : B × (J → Q) => p.2 j) ⁻¹' t) = mixed ρ k (u j) t := by
  classical
  let T := Function.update (fun _ : J => (univ : Set Q)) j t
  have hT (i : J) : MeasurableSet (T i) := by
    by_cases h : i = j
    · subst i; simpa [T] using ht
    · simp [T,h]
  have e : ((fun p : B × (J → Q) => p.2 j) ⁻¹' t) = univ ×ˢ univ.pi T := by
    unfold T
    rw [univ_pi_update_univ]
    ext x
    simp [Function.eval]
  rw [e, draw_box ρ k u MeasurableSet.univ hT, Measure.restrict_univ, mixed_apply ρ k _ ht]
  apply lintegral_congr
  intro b
  rw [Finset.prod_eq_single j]
  · simp [T]
  · intro i _ h
    simp [T,h]
  · simp

variable {v : Ω → B × (J → Q)} {p : Ω → J → U}

omit [IsProbabilityMeasure μ] in
theorem Given.focus (h : Given μ R v p (draw ρ k)) (j : J) :
    Given μ R (fun ω => (v ω).2 j) (fun ω => p ω j) (mixed ρ k) := by
  refine ⟨(measurable_pi_apply j).comp h.1, ?_⟩
  intro a ha t ht
  have eq := h.2 a ha _ (((measurable_pi_apply j).comp measurable_snd) ht)
  simp only [Function.comp_def] at eq
  simp_rw [draw_one ρ k _ j ht] at eq
  exact eq

omit [IsProbabilityMeasure μ] in
theorem Given.label (h : Given μ R v p (draw ρ k)) {a : Set Ω} (ha : MeasurableSet[R] a)
    {c : Set B} (hc : MeasurableSet c) :
    μ (a ∩ (fun ω => (v ω).1) ⁻¹' c) = μ a * ρ c := by
  have eq : (fun ω => (v ω).1) ⁻¹' c = v ⁻¹' (c ×ˢ univ) := by
    ext ω
    simp
  have aux (u : J → U) : draw ρ k u (c ×ˢ univ) = ρ c := by
    rw [draw, Kernel.compProd_apply_prod hc MeasurableSet.univ, Kernel.const_apply]
    simp
  rw [eq, h.2 _ ha _ (hc.prod MeasurableSet.univ)]
  simp_rw [aux]
  rw [setLIntegral_const, mul_comm]

end Marginal

section Pair

variable {P : Type} [MeasurableSpace P] {p : Ω → P} {q : Ω → Q} {s : Ω → U} {e : P → U} {K : Kernel U Q} [IsMarkovKernel K]

omit [IsProbabilityMeasure μ] [IsMarkovKernel K] in
theorem Given.shrink (h : Given μ R q s K) (hS : S ≤ R)
    (hs : Measurable[S] s) : Given μ S q s K :=
  ⟨hs, fun a ha => h.2 a (hS _ ha)⟩

theorem Given.pair_map (hR : R ≤ m) (hp : Measurable[R] p) (hq : Measurable q)
    (he : Measurable e) (ep : ∀ᵐ ω ∂μ, s ω = e (p ω)) (h : Given μ R q s K) :
    μ.map (fun ω => (p ω,q ω)) = (μ.map p) ⊗ₘ (K.comap e he) := by
  have hm := hp.mono hR le_rfl
  refine Measure.ext_of_generateFrom_of_iUnion _ (fun _ => univ)
    generateFrom_prod.symm isPiSystem_prod ?_ ?_ (fun _ => measure_ne_top _ _) ?_
  · ext x
    exact ⟨fun _ => mem_univ _, fun _ => mem_iUnion.mpr ⟨0,mem_univ _⟩⟩
  · intro n
    exact ⟨univ, MeasurableSet.univ, univ, MeasurableSet.univ, by simp⟩
  · rintro _ ⟨a,ha,t,ht,rfl⟩
    have ha' : MeasurableSet a := ha
    have ht' : MeasurableSet t := ht
    rw [Measure.map_apply (hm.prodMk hq) (ha'.prod ht'),
      Measure.compProd_apply_prod ha' ht', setLIntegral_map ha'
        ((K.comap e he).measurable_coe ht') hm]
    refine (h.2 _ (hp ha') _ ht').trans ?_
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae ep] with ω hω
    rw [hω]
    rfl

omit [IsProbabilityMeasure μ] [IsMarkovKernel K] in
theorem Given.marginal (hR : R ≤ m) (hq : Measurable q) (h : Given μ R q s K) :
    μ.map q = K ∘ₘ μ.map s := by
  ext t ht
  rw [Measure.map_apply hq ht, Measure.bind_apply ht K.aemeasurable,
    lintegral_map (K.measurable_coe ht) (h.1.mono hR le_rfl)]
  simpa using h.2 univ MeasurableSet.univ _ ht


/-- An event true of the square supplies witnesses for almost all
admissible pairs. No measurability of the projected property is needed. -/
theorem Given.witnesses [StandardBorelSpace Ω] [StandardBorelSpace P]
    [StandardBorelSpace Q] (hR : R ≤ m) (hp : Measurable[R] p)
    (hq : Measurable q) (he : Measurable e) (ep : ∀ᵐ ω ∂μ, s ω = e (p ω))
    (h : Given μ R q s K) {good : Ω → Prop} (hg : ∀ᵐ ω ∂μ, good ω) :
    ∀ᵐ a ∂μ.map p, ∀ᵐ b ∂K (e a), ∃ ω, p ω = a ∧ q ω = b ∧ good ω := by
  have hpair := ae_sections ((hp.mono hR le_rfl).prodMk hq) hg
  rw [h.pair_map hR hp hq he ep] at hpair
  filter_upwards [Measure.ae_ae_of_ae_compProd hpair] with a ha
  filter_upwards [ha] with b hb
  obtain ⟨ω,heq,hw⟩ := hb
  exact ⟨ω,(Prod.mk.inj heq).1,(Prod.mk.inj heq).2,hw⟩

theorem Given.readable [StandardBorelSpace Ω] [StandardBorelSpace U] [StandardBorelSpace Q]
    (hR : R ≤ m) (hq : Measurable q) (h : Given μ R q s K)
    {u : Q → U} (eq : ∀ᵐ ω ∂μ, s ω = u (q ω)) :
    ∀ᵐ z ∂μ.map s, ∀ᵐ b ∂K z, u b = z := by
  have hh := h.witnesses hR h.1 hq measurable_id (ae_of_all _ fun _ => rfl) eq
  filter_upwards [hh] with z hz
  filter_upwards [hz] with b hb
  obtain ⟨ω,rfl,rfl,hw⟩ := hb
  exact hw.symm

/-- The two parameters on a diagonal are conditionally independent and
identically distributed. Here the equal marginal and the two cell readings
come from the common coordinate of the square. -/
theorem Given.diagonal [StandardBorelSpace Ω] [StandardBorelSpace U] [StandardBorelSpace Q]
    {p : Ω → Q} {u : Q → U}
    (hR : R ≤ m) (hp : Measurable[R] p) (hq : Measurable q) (hu : Measurable u)
    (ep : ∀ᵐ ω ∂μ, s ω = u (p ω)) (eq : ∀ᵐ ω ∂μ, s ω = u (q ω))
    (same : μ.map p = μ.map q) (h : Given μ R q s K)
    {good : Ω → Prop} (hg : ∀ᵐ ω ∂μ, good ω) :
    ∀ᵐ z ∂μ.map s, ∀ᵐ a ∂K z, ∀ᵐ b ∂K z,
      ∃ ω, s ω = z ∧ p ω = a ∧ q ω = b ∧ good ω := by
  have read := h.readable hR hq eq
  have hb := h.witnesses hR hp hq hu ep (ep.and hg)
  rw [same, h.marginal hR hq] at hb
  filter_upwards [read, Measure.ae_ae_of_ae_comp hb] with z hz hz'
  filter_upwards [hz,hz'] with a ha ha'
  rw [ha] at ha'
  filter_upwards [ha'] with b hbb
  obtain ⟨ω,pa,qb,eqp,hw⟩ := hbb
  exact ⟨ω,eqp.trans ((congrArg u pa).trans ha),pa,qb,hw⟩

end Pair
end Dynamics.JointRotation.Plane.Shared
end
end

-- Source module Dynamics.AdvanceSquareOccurrence
section
/-!
# Conditional occurrence of partners in a square

After fixing the row parameter, the column label is still drawn once.
Conditional on these two variables, any matched occurrence events in
distinct selected columns must have the same probability, zero or one.
The conclusion applies simultaneously to the whole enumerated row list.
-/
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
noncomputable section
namespace Dynamics.JointRotation.Plane.Shared

variable {Ω B Q U P J : Type} [Fintype J] [MeasurableSpace B] [MeasurableSpace Q]
  [MeasurableSpace P] [MeasurableSpace U] {R : MeasurableSpace Ω} [m : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ρ : Measure B} [IsProbabilityMeasure ρ]
  {k : Kernel (B × U) Q} [IsMarkovKernel k]

private theorem pi_coordinate (ν : J → Measure Q) [∀ i, IsProbabilityMeasure (ν i)]
    (i : J) : (Measure.pi ν).map (fun y => y i) = ν i := by
  classical
  ext s hs
  rw [Measure.map_apply (measurable_pi_apply i) hs]
  change Measure.pi ν (Function.eval i ⁻¹' s) = _
  rw [← univ_pi_update_univ, Measure.pi_pi, Finset.prod_eq_single i]
  · simp
  · intro j _ h
    simp [Function.update_of_ne h]
  · simp

theorem pi_coincidence (ν : J → Measure Q) [∀ i, IsProbabilityMeasure (ν i)]
    {i j : J} (ne : i ≠ j) {s t : Set Q} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (same : ∀ᵐ q ∂Measure.pi ν, q i ∈ s ↔ q j ∈ t) :
    ν i s = ν j t ∧ (ν i s = 0 ∨ ν i s = 1) := by
  let x := fun (i : J) (q : J → Q) => q i
  let D := Measure.pi ν
  have marg (i) : D.map (x i) = ν i := pi_coordinate ν i
  have hi : iIndepFun x D := by
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (measurable_pi_apply i).aemeasurable)).mpr
    change D.map (fun q i => x i q) = Measure.pi (fun i => D.map (x i))
    simp_rw [marg]
    exact Measure.map_id
  have mass (i : J) (a : Set Q) (ha : MeasurableSet a) : D (x i ⁻¹' a) = ν i a := by
    rw [← marg i]
    exact (Measure.map_apply (measurable_pi_apply i) ha).symm
  have eq : x i ⁻¹' s =ᵐ[D] x j ⁻¹' t := same.mono fun _ h => propext h
  have eq' : (x i ⁻¹' s ∩ x j ⁻¹' t : Set (J → Q)) =ᵐ[D] x i ⁻¹' s := by
    filter_upwards [same] with q h
    exact propext (and_iff_left_of_imp h.mp)
  have e := measure_congr eq
  have h := (hi.indepFun ne).measure_inter_preimage_eq_mul s t hs ht
  rw [measure_congr eq', mass i s hs, mass j t ht] at h
  rw [mass i s hs, mass j t ht] at e
  refine ⟨e, ?_⟩
  by_cases hz : ν i s = 0
  · exact Or.inl hz
  · exact Or.inr (e.trans ((ENNReal.mul_eq_left hz (measure_ne_top _ _)).mp h.symm))

variable [StandardBorelSpace Ω] [StandardBorelSpace Q] [StandardBorelSpace B]
  [StandardBorelSpace P]
  {p : Ω → P} {v : Ω → B × (J → Q)} {s : Ω → J → U} {u : P → J → U}

/-- Disintegrate the square over the row parameter, then over exactly
one column label. A good square exists for each typical full sample. -/
theorem Given.samples (hR : R ≤ m) (hp : Measurable[R] p)
    (hv : Measurable v) (hu : Measurable u) (ep : ∀ᵐ ω ∂μ, s ω = u (p ω))
    (h : Given μ R v s (draw ρ k)) {good : Ω → Prop} (hg : ∀ᵐ ω ∂μ, good ω) :
    ∀ᵐ a ∂μ.map p, ∀ᵐ b ∂ρ, ∀ᵐ q ∂Measure.pi (fun i => k (b,u a i)),
      ∃ ω, p ω = a ∧ v ω = (b,q) ∧ good ω := by
  filter_upwards [h.witnesses hR hp hv hu ep hg] with a ha
  unfold draw at ha
  exact Kernel.ae_ae_of_ae_compProd ha

/-- First binary assertion of the occurrence-set argument in §6. The
events may depend on the row parameter and the list index. -/
theorem Given.matched_occurrence (hR : R ≤ m) (hp : Measurable[R] p)
    (hv : Measurable v) (hu : Measurable u) (ep : ∀ᵐ ω ∂μ, s ω = u (p ω))
    (h : Given μ R v s (draw ρ k)) {I : Type} (E : I → P → J → Set Q)
    (he : ∀ n a i, MeasurableSet (E n a i))
    (matchings : ∀ᵐ ω ∂μ, ∀ n i j,
      (v ω).2 i ∈ E n (p ω) i ↔ (v ω).2 j ∈ E n (p ω) j) :
    ∀ᵐ a ∂μ.map p, ∀ᵐ b ∂ρ, ∀ n i j, i ≠ j →
      k (b,u a i) (E n a i) = k (b,u a j) (E n a j) ∧
      (k (b,u a i) (E n a i) = 0 ∨ k (b,u a i) (E n a i) = 1) := by
  filter_upwards [h.samples hR hp hv hu ep matchings] with a ha
  filter_upwards [ha] with b hb
  intro n i j ne
  apply pi_coincidence (fun l => k (b,u a l)) ne (he n a i) (he n a j)
  filter_upwards [hb] with q hq
  obtain ⟨ω,hp',hv',hw⟩ := hq
  rw [hp',hv'] at hw
  exact hw n i j

end Dynamics.JointRotation.Plane.Shared
end
end

-- Source module Dynamics.AdvanceSquareProfiles
section
/-!
# Matched profiles form a countable family

Passing to a second coordinate of a parameter with product pair law
preserves the fixed marginal conditionally on the first coordinate.
An occurrence of a local line supplies a partner with the same profile
in this second coordinate. Thus every listed profile belongs to a single
countable set up to null sets. No probability weights on the lists are needed.
-/
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

noncomputable section
namespace Dynamics.JointRotation.Plane.Shared

variable {U Q Ω : Type} [MeasurableSpace U] [MeasurableSpace Q]
  {R : MeasurableSpace Ω} [m : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure U} [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure μ] in
/-- The proper pair marginal gives the same state law in the second
coordinate for almost every choice of the first coordinate. -/
theorem Given.partner [StandardBorelSpace U] {q : Ω → Q} {s : Ω → U}
    {K : Kernel U Q} [IsMarkovKernel K] (hR : R ≤ m)
    (h : Given μ R q s K) (hq : Measurable q) {t : Q → U} (ht : Measurable t)
    (law : μ.map (fun ω => (s ω,t (q ω))) = ν.prod ν) :
    ∀ᵐ u ∂ν, (K u).map t = ν := by
  have hs := h.1.mono hR le_rfl
  have marg : μ.map s = ν := by
    have he := congrArg Measure.fst law
    rw [Measure.fst_prod] at he
    unfold Measure.fst at he
    rw [Measure.map_map measurable_fst (hs.prodMk (show Measurable (fun ω => t (q ω)) from ht.comp hq))] at he
    exact he
  haveI : IsMarkovKernel (K.map t) := Kernel.IsMarkovKernel.map K ht
  have e : ν ⊗ₘ K.map t = ν ⊗ₘ Kernel.const U ν := by
    rw [Measure.compProd_const, ← law]
    refine Measure.ext_of_generateFrom_of_iUnion _ (fun _ => univ)
      generateFrom_prod.symm isPiSystem_prod ?_ ?_ (fun _ => measure_ne_top _ _) ?_
    · ext x
      exact ⟨fun _ => mem_univ _, fun _ => mem_iUnion.mpr ⟨0,mem_univ _⟩⟩
    · intro n
      exact ⟨univ, MeasurableSet.univ, univ, MeasurableSet.univ, by simp⟩
    · rintro _ ⟨a,ha,b,hb,rfl⟩
      have ha' : MeasurableSet a := ha
      have hb' : MeasurableSet b := hb
      rw [Measure.map_apply (hs.prodMk (show Measurable (fun ω => t (q ω)) from ht.comp hq)) (ha'.prod hb'),
        Measure.compProd_apply_prod ha' hb', ← marg, setLIntegral_map ha'
          ((K.map t).measurable_coe hb') hs]
      simp_rw [Kernel.map_apply' K ht _ hb']
      exact (h.2 _ (h.1 ha') _ (ht hb')).symm
  filter_upwards [Kernel.ae_eq_of_compProd_eq e] with u hu
  rw [Kernel.map_apply K ht, Kernel.const_apply] at hu
  exact hu

/-- One may index the profiles by equivalence classes of sets. All that
is required about those classes is measurability of each level set. -/
theorem countable_profiles {I N H : Type} [Countable I] [Countable N]
    (K : I → Kernel U Q) (other : I → Q → U) (hm : ∀ i, Measurable (other i))
    (pair : ∀ i, ∀ᵐ u ∂ν, (K i u).map (other i) = ν)
    (profile : N → U → H) (defined : N → Set U)
    (level : ∀ n a, MeasurableSet {u | profile n u = a})
    (event : I → N → U → Set Q)
    (positive : ∀ᵐ u ∂ν, ∀ n, u ∈ defined n → ∃ i, 0 < K i u (event i n u))
    (matchings : ∀ i, ∀ᵐ u ∂ν, ∀ᵐ q ∂K i u, ∀ n, u ∈ defined n → q ∈ event i n u →
      ∃ k, profile k (other i q) = profile n u) :
    ∃ C : Set H, C.Countable ∧ ∀ᵐ u ∂ν, ∀ n, u ∈ defined n → profile n u ∈ C := by
  let A (n : N) := {a : H | 0 < ν {u | profile n u = a}}
  have count (n : N) : (A n).Countable := by
    apply Measure.countable_meas_pos_of_disjoint_iUnion (level n)
    exact fun _ _ ne => Disjoint.preimage (profile n) (disjoint_singleton.mpr ne)
  refine ⟨⋃ n, A n, countable_iUnion count, ?_⟩
  filter_upwards [positive, ae_all_iff.mpr pair, ae_all_iff.mpr matchings] with u hp hu hh
  intro n hn
  obtain ⟨i,hi⟩ := hp n hn
  let C := ⋃ k, {z | profile k z = profile n u}
  have hc : MeasurableSet C := MeasurableSet.iUnion fun k => level k _
  have hpos : 0 < ν C := by
    rw [← hu i, Measure.map_apply (hm i) hc]
    refine hi.trans_le (measure_mono_ae ?_)
    filter_upwards [hh i] with q hq
    intro h
    exact mem_iUnion.mpr (hq n hn h)
  by_contra he
  have zero (k : N) : ν {z | profile k z = profile n u} = 0 :=
    nonpos_iff_eq_zero.mp (not_lt.mp fun h => he (mem_iUnion.mpr ⟨k,h⟩))
  exact hpos.ne' (measure_iUnion_null zero)


/-- Transfer any a.e. assertion at matched parameters to a listed
line of positive conditional occurrence probability. For the binary
occurrence assertion use the event of having probability zero or one.
The parameter witnessing occurrence can be chosen before the label. -/
theorem Given.localize [StandardBorelSpace Ω] [StandardBorelSpace U] [StandardBorelSpace Q]
    {q : Ω → Q} {s : Ω → U} {K : Kernel U Q} [IsMarkovKernel K] (hR : R ≤ m)
    (h : Given μ R q s K) (hq : Measurable q) {e : Q → U}
    (eq : ∀ᵐ ω ∂μ, s ω = e (q ω)) {N : Type} (event : N → U → Set Q)
    {B : Type} [MeasurableSpace B] {ρ : Measure B} (test : N → U → B → Prop)
    (at_row : ∀ᵐ a ∂μ.map q, ∀ᵐ b ∂ρ, ∀ n, a ∈ event n (e a) → test n (e a) b) :
    ∀ᵐ u ∂μ.map s, ∀ n, 0 < K u (event n u) → ∀ᵐ b ∂ρ, test n u b := by
  rw [h.marginal hR hq] at at_row
  filter_upwards [h.readable hR hq eq, Measure.ae_ae_of_ae_comp at_row] with u hu hr
  intro n pos
  by_contra fail
  have bad : ∀ᵐ a ∂K u, a ∉ event n u := by
    filter_upwards [hu,hr] with a ha ha'
    rw [ha] at ha'
    exact fun hit => fail (ha'.mono fun _ h' => h' n hit)
  exact pos.ne' (by simpa [ae_iff] using bad)

end Dynamics.JointRotation.Plane.Shared
end
end

-- Source module Dynamics.AdvanceSquareGates
section
/-! # Occurrence sets modulo null sets

A profile is encoded by the class of all parameter and index pairs giving
the same vector of events modulo null sets. The level sets of this code
are measurable by Tonelli. Each class of positive occurrence therefore
admits representatives from one countable family. Equality across slots
uses only the two indicated pair marginals.
-/
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
noncomputable section
namespace Dynamics.JointRotation.Plane.Shared

variable {I N U B : Type} [MeasurableSpace U] [MeasurableSpace B]
  {ρ : Measure B}

def signature (ρ : Measure B) (E : N → I → U → Set B) (n : N) (u : U) : Set (N × U) :=
  {p | ∀ i, E n i u =ᵐ[ρ] E p.1 i p.2}

omit [MeasurableSpace U] in
theorem signature_eq {E : N → I → U → Set B} {n k : N} {u w : U} :
    signature ρ E n u = signature ρ E k w ↔ ∀ i, E n i u =ᵐ[ρ] E k i w := by
  constructor
  · intro h
    have hw : (k,w) ∈ signature ρ E k w := fun _ => EventuallyEq.rfl
    rw [← h] at hw
    exact hw
  · intro h
    ext p
    exact ⟨fun e i => (h i).symm.trans (e i), fun e i => (h i).trans (e i)⟩

variable [SFinite ρ]

private theorem measured_eq {D : U → Set B} (hd : MeasurableSet {p : U × B | p.2 ∈ D p.1})
    {a : Set B} (ha : MeasurableSet a) : MeasurableSet {u | D u =ᵐ[ρ] a} := by
  have hm : Measurable (fun u => ρ (D u \ a)) :=
    measurable_measure_prodMk_left (ν := ρ) (hd.diff (measurable_snd ha))
  have hn : Measurable (fun u => ρ (a \ D u)) :=
    measurable_measure_prodMk_left (ν := ρ) ((measurable_snd ha).diff hd)
  simp_rw [ae_eq_set]
  exact (hm (measurableSet_singleton 0)).inter (hn (measurableSet_singleton 0))

theorem signature_level [Countable I] {E : N → I → U → Set B}
    (he : ∀ n i, MeasurableSet {z : U × B | z.2 ∈ E n i z.1})
    (n : N) (a : Set (N × U)) : MeasurableSet {u | signature ρ E n u = a} := by
  by_cases h : ∃ v, signature ρ E n v = a
  · obtain ⟨v,rfl⟩ := h
    simp_rw [signature_eq, setOf_forall]
    exact MeasurableSet.iInter fun i =>
      measured_eq (he n i) (measurable_prodMk_left (he n i))
  · push_neg at h
    simp [h]

/-- Countably many actual representatives of the profiles, with no
separability assumption on the set of profile codes. -/
theorem profile_representatives [Countable I] [Countable N]
    {Q : Type} [MeasurableSpace Q] {ν : Measure U} [IsProbabilityMeasure ν]
    (K : I → Kernel U Q) (other : I → Q → U) (hm : ∀ i, Measurable (other i))
    (pair : ∀ i, ∀ᵐ u ∂ν, (K i u).map (other i) = ν)
    {E : N → I → U → Set B} (he : ∀ n i, MeasurableSet {z : U × B | z.2 ∈ E n i z.1})
    (defined : N → Set U) (event : I → N → U → Set Q)
    (positive : ∀ᵐ u ∂ν, ∀ n, u ∈ defined n → ∃ i, 0 < K i u (event i n u))
    (matchings : ∀ i, ∀ᵐ u ∂ν, ∀ᵐ q ∂K i u, ∀ n, u ∈ defined n → q ∈ event i n u →
      ∃ k, ∀ j, E k j (other i q) =ᵐ[ρ] E n j u) :
    ∃ D : Set (I → Set B), D.Countable ∧
      (∀ d ∈ D, ∀ i, MeasurableSet (d i)) ∧
      ∀ᵐ u ∂ν, ∀ n, u ∈ defined n → ∃ d ∈ D, ∀ i, E n i u =ᵐ[ρ] d i := by
  obtain ⟨C,hC,hits⟩ := countable_profiles K other hm pair (signature ρ E) defined
    (signature_level he) event positive (by simpa only [signature_eq] using matchings)
  let code := fun p : N × U => signature ρ E p.1 p.2
  let T := C ∩ Set.range code
  haveI : Countable T := (hC.mono (inter_subset_left (t := Set.range code))).to_subtype
  choose rep hr using fun a : T => a.property.2
  let d := fun a : T => fun i => E (rep a).1 i (rep a).2
  refine ⟨Set.range d, countable_range d, ?_, ?_⟩
  · rintro _ ⟨a,rfl⟩ i
    exact measurable_prodMk_left (he (rep a).1 i)
  · filter_upwards [hits] with u hu
    intro n hn
    let a : T := ⟨signature ρ E n u,hu n hn,⟨(n,u),rfl⟩⟩
    exact ⟨d a,mem_range_self _,signature_eq.mp (hr a).symm⟩

section Equal

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {ν : Measure U}
  [IsProbabilityMeasure ν] {b : Ω → B} {x y : Ω → U} {A D : Set B} {C : Set U}

omit [SFinite ρ] in
private theorem gate_diff (hb : Measurable b) (hx : Measurable x)
    (law : μ.map (fun ω => (b ω,x ω)) = ρ.prod ν)
    (ha : MeasurableSet A) (hd : MeasurableSet D) (hc : MeasurableSet C) (pos : 0 < ν C)
    (same : ∀ᵐ ω ∂μ, b ω ∈ A ∧ x ω ∈ C → b ω ∈ D) : ρ (A \ D) = 0 := by
  have eq : ρ (A \ D) * ν C = 0 := by
    rw [← Measure.prod_prod, ← law, Measure.map_apply (hb.prodMk hx) ((ha.diff hd).prod hc)]
    have h : ∀ᵐ ω ∂μ, (b ω,x ω) ∉ (A \ D) ×ˢ C :=
      same.mono fun _ hh h' => h'.1.2 (hh ⟨h'.1.1,h'.2⟩)
    simpa only [ae_iff, not_not] using h
  exact (mul_eq_zero.mp eq).resolve_right pos.ne'

omit [SFinite ρ] in
/-- Matched events for a profile of positive support identify its
representatives at any two slots modulo null sets. -/
theorem gates_equal (hb : Measurable b) (hx : Measurable x) (hy : Measurable y)
    (lx : μ.map (fun ω => (b ω,x ω)) = ρ.prod ν)
    (ly : μ.map (fun ω => (b ω,y ω)) = ρ.prod ν)
    (ha : MeasurableSet A) (hd : MeasurableSet D) (hc : MeasurableSet C) (pos : 0 < ν C)
    (same : ∀ᵐ ω ∂μ, (b ω ∈ A ∧ x ω ∈ C) ↔ (b ω ∈ D ∧ y ω ∈ C)) :
    A =ᵐ[ρ] D := by
  exact ae_eq_set.mpr ⟨gate_diff hb hx lx ha hd hc pos (same.mono fun _ h e => (h.mp e).1),
    gate_diff hb hy ly hd ha hc pos (same.mono fun _ h e => (h.mpr e).1)⟩

end Equal
end Dynamics.JointRotation.Plane.Shared
end
end

-- Source module Dynamics.AdvanceSquareSelection
section
/-! # One countable family for choosing profiles

Use an index for each triple of list position, slot and realized profile
class. Each index has a measurable local domain and a fixed measurable
event in the label space. For almost every common label, evaluation on
every domain agrees with the original event on almost every fiber. At
the same label every finite selection of active indices has positive
intersection, even if chosen after the label.
-/
open MeasureTheory ProbabilityTheory Filter Set
open Dynamics.JointRotation.Join
noncomputable section
namespace Dynamics.JointRotation.Plane.Shared

variable {N I U B : Type} [Countable N] [Countable I]
  [MeasurableSpace U] [MeasurableSpace B]
  {ν : Measure U} [IsProbabilityMeasure ν] {ρ : Measure B} [IsProbabilityMeasure ρ]

private theorem section_transfer {E : U → Set B} {A : Set U} {D : Set B}
    (he : MeasurableSet {p : U × B | p.2 ∈ E p.1})
    (ha : MeasurableSet A) (hd : MeasurableSet D)
    (agree : ∀ u ∈ A, E u =ᵐ[ρ] D) :
    ∀ᵐ b ∂ρ, ∀ᵐ u ∂ν, u ∈ A → (b ∈ E u ↔ b ∈ D) := by
  let f := fun u b => u ∈ A → (b ∈ E u ↔ b ∈ D)
  have hm : MeasurableSet {p : U × B | f p.1 p.2} := by
    have eq : {p : U × B | f p.1 p.2} =
        (Prod.fst ⁻¹' A)ᶜ ∪ (({p : U × B | p.2 ∈ E p.1} ∩ Prod.snd ⁻¹' D) ∪
          ({p : U × B | p.2 ∈ E p.1}ᶜ ∩ (Prod.snd ⁻¹' D)ᶜ)) := by
      ext p
      simp only [f,mem_setOf_eq,mem_union,mem_compl_iff,mem_preimage,mem_inter_iff]
      tauto
    rw [eq]
    exact (measurable_fst ha).compl.union ((he.inter (measurable_snd hd)).union
      (he.compl.inter (measurable_snd hd).compl))
  apply (Measure.ae_ae_comm (p := f) hm).mp
  filter_upwards with u
  by_cases h : u ∈ A
  · filter_upwards [agree u h] with b hb
    exact fun _ => iff_of_eq hb
  · exact ae_of_all _ fun _ hu => (h hu).elim

/-- Countable domains, simultaneous profile evaluation and positive
intersections from positive conditional occurrence and partner matching.
Neither a countable range of the profile assignment nor a robust choice
of the column label is an input. -/
theorem robust_selection {Q : Type} [MeasurableSpace Q]
    (K : I → Kernel U Q) (other : I → Q → U) (hm : ∀ i, Measurable (other i))
    (pair : ∀ i, ∀ᵐ u ∂ν, (K i u).map (other i) = ν)
    {E : N → I → U → Set B} (he : ∀ n i, MeasurableSet {z : U × B | z.2 ∈ E n i z.1})
    (defined : N → Set U) (hd : ∀ n, MeasurableSet (defined n)) (event : I → N → U → Set Q)
    (positive : ∀ᵐ u ∂ν, ∀ n, u ∈ defined n → ∃ i, 0 < K i u (event i n u))
    (matchings : ∀ i, ∀ᵐ u ∂ν, ∀ᵐ q ∂K i u, ∀ n, u ∈ defined n → q ∈ event i n u →
      ∃ k, ∀ j, E k j (other i q) =ᵐ[ρ] E n j u) :
    ∃ (J : Type) (_ : Countable J) (P : J → Set B) (A : J → Set U)
      (index : J → N) (slot : J → I),
      (∀ j, MeasurableSet (P j) ∧ MeasurableSet (A j) ∧ A j ⊆ defined (index j)) ∧
      (∀ᵐ u ∂ν, ∀ n, u ∈ defined n → ∀ i, ∃! j, index j = n ∧ slot j = i ∧ u ∈ A j) ∧
      (∀ᵐ b ∂ρ, RobustProfiles ρ P b ∧
        ∀ᵐ u ∂ν, ∀ j, u ∈ A j → (b ∈ E (index j) (slot j) u ↔ b ∈ P j)) := by
  obtain ⟨C,hC,hits⟩ := countable_profiles K other hm pair (signature ρ E) defined
    (signature_level he) event positive (by simpa only [signature_eq] using matchings)
  let code := fun p : N × U => signature ρ E p.1 p.2
  let T := C ∩ Set.range code
  haveI : Countable T := (hC.mono (inter_subset_left (t := Set.range code))).to_subtype
  choose rep hr using fun a : T => a.property.2
  let J := N × I × T
  let P := fun j : J => E (rep j.2.2).1 j.2.1 (rep j.2.2).2
  let A := fun j : J => defined j.1 ∩ {u | signature ρ E j.1 u = j.2.2.val}
  have hp (j : J) : MeasurableSet (P j) :=
    measurable_prodMk_left (he (rep j.2.2).1 j.2.1)
  have ha (j : J) : MeasurableSet (A j) := (hd _).inter (signature_level he _ _)
  refine ⟨J, inferInstance, P, A, Prod.fst, fun j => j.2.1,
    fun j => ⟨hp j,ha j,inter_subset_left⟩, ?_, ?_⟩
  · filter_upwards [hits] with u hu
    intro n hn i
    let a : T := ⟨signature ρ E n u,hu n hn,⟨(n,u),rfl⟩⟩
    refine ⟨(n,i,a),⟨rfl,rfl,hn,rfl⟩,?_⟩
    rintro ⟨n',i',a'⟩ ⟨rfl,rfl,_,eq⟩
    exact Prod.ext rfl (Prod.ext rfl (Subtype.ext eq.symm))
  · have transfer (j : J) :
        ∀ᵐ b ∂ρ, ∀ᵐ u ∂ν, u ∈ A j → (b ∈ E j.1 j.2.1 u ↔ b ∈ P j) := by
      apply section_transfer (he _ _) (ha j) (hp j)
      intro u hu
      have eq : signature ρ E j.1 u = code (rep j.2.2) := hu.2.trans (hr j.2.2).symm
      exact signature_eq.mp eq j.2.1
    filter_upwards [ae_robust_profiles ρ P, ae_all_iff.mpr transfer] with b hb hb'
    exact ⟨hb,ae_all_iff.mpr hb'⟩

end Dynamics.JointRotation.Plane.Shared
end
end
