import Dynamics.ThirdReduction
import Dynamics.ThirdRetained
import Dynamics.FourthCoding

/-! At a single supporting law every slot sees the same Kronecker information.
A test function need only be measurable. The phases are allowed to depend on
the supporting law, the slots and the eigenfunction. -/
open Filter MeasureTheory Topology Finset
open scoped ComplexConjugate Classical
noncomputable section
namespace Dynamics.JointRotation.Join
open Diagonal

set_option maxHeartbeats 600000
set_option synthInstance.maxSize 768

variable {X ι : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

private theorem rigid_mean {F : X → ℂ} (mF : Measurable F) (bF : ∀ᵐ x ∂μ, ‖F x‖ = 1)
    (unit : ‖∫ x, F x ∂μ‖ = 1) :
    ∀ᵐ x ∂μ, F x = ∫ y, F y ∂μ := by
  let c := ∫ x, F x ∂μ
  have nc : ‖c‖ = 1 := unit
  have hF : Integrable F μ := (integrable_const (1:ℝ)).mono'
    mF.aestronglyMeasurable (bF.mono fun _ h => h.le)
  have hR : Integrable (fun x => (F x * conj c).re) μ := (hF.mul_const (conj c)).re
  let G (x : X) := 1 - (F x * conj c).re
  have hG : Integrable G μ := (integrable_const _).sub hR
  have h0 : (∫ x, G x ∂μ) = 0 := by
    dsimp only [G]
    rw [integral_sub (integrable_const _) hR, integral_const, measureReal_univ_eq_one, one_smul,
      show (∫ x, (F x * conj c).re ∂μ) = (∫ x, F x * conj c ∂μ).re from integral_re (hF.mul_const _),integral_mul_const]
    change 1 - (c * conj c).re = 0
    simp [Complex.mul_conj,Complex.normSq_eq_norm_sq,nc]
  have nn : 0 ≤ᵐ[μ] G := by
    filter_upwards [bF] with x hx
    exact sub_nonneg.mpr ((Complex.re_le_norm _).trans (by
      rw [norm_mul,RCLike.norm_conj,hx,nc,one_mul]))
  have hz := (integral_eq_zero_iff_of_nonneg_ae nn hG).mp h0
  filter_upwards [hz,bF] with x hx hy
  change 1 - (F x * conj c).re = 0 at hx
  change F x = c
  apply sub_eq_zero.mp
  apply Complex.normSq_eq_zero.mp
  rw [Complex.normSq_sub,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,nc,hy]
  linarith

variable [Fintype ι] {K : Type} [MeasurableSpace K] [TopologicalSpace K]
  [TopologicalSpace.MetrizableSpace K] [BorelSpace K] [SecondCountableTopology K] [CompactSpace K]
  {U : ι → Equiv.Perm X} {code : X → K} {hu : ∀ i, Pres μ (U i)} {hc : Measurable code}
  {θ : ProbabilityMeasure (Slots ι → K)} {q : ℕ → PairTimes ι → ℝ} {u : Ultrafilter ℕ}

/-- Rigidity at a support point. A deterministic, possibly layout-dependent
phase relation on graphs gives a deterministic phase relation at this law. -/
theorem Occurs.phase (occ : Occurs q u (pointLaw hu hc) θ)
    {g : K → ℂ} (mg : Measurable g) (bg : ∀ x, ‖g x‖ ≤ 1)
    (ng : ∀ᵐ x ∂μ, ‖g (code x)‖ = 1)
    (i j : Slots ι)
    (phase : ∀ p l, ∃ c : Circle, ∀ᵐ x ∂μ,
      g (observed U code p x l) = (c : ℂ) * g (code x)) :
    ∃ c : Circle, ∀ᵐ y ∂θ.toMeasure, g (y i) = (c : ℂ) * g (y j) := by
  by_cases ne : i = j
  · exact ⟨1,ae_of_all _ fun _ => by simp [ne]⟩
  haveI : IsProbabilityMeasure (μ.map code) := isProbabilityMeasure_map hc.aemeasurable
  let f : Tests ι K := fun l x =>
    (if l = i then g x else 1) * (if l = j then conj (g x) else 1)
  have bf (l) : BM (f l) := by
    refine ⟨?_,1,zero_le_one,?_⟩
    · dsimp only [f]
      apply Measurable.mul
      · split <;> first | exact mg | exact measurable_const
      · split <;> first | exact Complex.continuous_conj.measurable.comp mg | exact measurable_const
    intro x
    dsimp only [f]
    rw [norm_mul]
    apply mul_le_one₀ _ (norm_nonneg _) _
    · split <;> simp [bg x]
    · split <;> simp [bg x]
  let F (y : Slots ι → K) := g (y i) * conj (g (y j))
  have mF : Measurable F := (mg.comp (measurable_pi_apply i)).mul
    (Complex.continuous_conj.measurable.comp (mg.comp (measurable_pi_apply j)))
  have tv (ν : ProbabilityMeasure (Slots ι → K)) :
      tensorValue f ν = ∫ y, F y ∂ν.toMeasure := by
    apply integral_congr_ae
    filter_upwards with y
    simp only [f,F,prod_mul_distrib,prod_ite_eq',mem_univ,if_true]
  have graphNorm (p : PairTimes ι) : ‖tensorValue f (pointLaw hu hc p)‖ = 1 := by
    obtain ⟨a,ha⟩ := phase p i
    obtain ⟨b,hb⟩ := phase p j
    have eq : (fun x => F (observed U code p x)) =ᵐ[μ] fun _ => (a:ℂ) * conj (b:ℂ) := by
      filter_upwards [ha,hb,ng] with x hx hy hz
      simp only [F,hx,hy,map_mul]
      rw [mul_mul_mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]
      simp
    rw [tv]
    change ‖∫ y, F y ∂μ.map (observed U code p)‖ = 1
    rw [integral_map (observed_meas hu hc p).aemeasurable mF.aestronglyMeasurable,
      integral_congr_ae eq,integral_const,measureReal_univ_eq_one,one_smul]
    simp
  have unit : ‖∫ y, F y ∂θ.toMeasure‖ = 1 := by
    rw [← tv]
    haveI := mem_closure_iff_nhdsWithin_neBot.mp occ.mem_closure
    have h := ((tensor_continuous_on (μ.map code) bf θ occ.marginal).mono
      (show Set.range (pointLaw hu hc) ⊆ {ν | Sides (μ.map code) ν} by
        rintro _ ⟨p,rfl⟩
        exact pointLaw.sides p)).norm
    apply tendsto_nhds_unique h.tendsto
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with ν hν
    obtain ⟨p,rfl⟩ := hν
    exact (graphNorm p).symm
  have side (l : Slots ι) : ∀ᵐ y ∂θ.toMeasure, ‖g (y l)‖ = 1 := by
    have mp : MeasurePreserving (fun y => y l) θ.toMeasure (μ.map code) :=
      ⟨measurable_pi_apply l,occ.marginal l⟩
    have a : ∀ᵐ y ∂μ.map code, ‖g y‖ = 1 :=
      (ae_map_iff hc.aemeasurable (measurableSet_eq_fun mg.norm measurable_const)).mpr ng
    exact mp.quasiMeasurePreserving.tendsto_ae.eventually a
  have bF : ∀ᵐ y ∂θ.toMeasure, ‖F y‖ = 1 := by
    filter_upwards [side i,side j] with y hi hj
    simp only [F,norm_mul,RCLike.norm_conj,hi,hj,one_mul]
  refine ⟨⟨_,mem_sphere_zero_iff_norm.mpr unit⟩,?_⟩
  filter_upwards [rigid_mean mF bF unit,side j] with y hy hj
  rw [← hy,show F y = g (y i) * conj (g (y j)) from rfl,mul_assoc,mul_comm (conj _),Complex.mul_conj,
    Complex.normSq_eq_norm_sq,hj]
  simp


/-- Intertwining is needed only for the single map for which the input is
an eigenfunction. All other shifts use commutation on the source. -/
theorem Occurs.eigen_phase (occ : Occurs q u (pointLaw hu hc) θ)
    (co : ∀ i l, Commute (U i) (U l)) {k : ι} (he : Ergodic (U k) μ)
    {V : Equiv.Perm K} (eq : ∀ x, code (U k x) = V (code x))
    {g : K → ℂ} (mg : Measurable g) {z : Circle}
    (hg : ∀ᵐ y ∂μ.map code, g (V y) = (z : ℂ) * g y) (i j : Slots ι) :
    ∃ c : Circle, ∀ᵐ y ∂θ.toMeasure, g (y i) = (c : ℂ) * g (y j) := by
  have eg : ∀ᵐ x ∂μ, (g ∘ code) (U k x) = (z : ℂ) * (g ∘ code) x := by
    filter_upwards [ae_of_ae_map hc.aemeasurable hg] with x hx
    simp only [Function.comp_apply,eq,hx]
  obtain ⟨r,hr⟩ := eigen_modulus he (mg.comp hc) eg
  have side (l : Slots ι) : ∀ᵐ y ∂θ.toMeasure, ‖g (y l)‖ = r := by
    have mp : MeasurePreserving (fun y => y l) θ.toMeasure (μ.map code) :=
      ⟨measurable_pi_apply l,occ.marginal l⟩
    have a : ∀ᵐ y ∂μ.map code, ‖g y‖ = r :=
      (ae_map_iff hc.aemeasurable (measurableSet_eq_fun mg.norm measurable_const)).mpr hr
    exact mp.quasiMeasurePreserving.tendsto_ae.eventually a
  by_cases zr : r = 0
  · refine ⟨1,?_⟩
    filter_upwards [side i,side j] with y hi hj
    rw [norm_eq_zero.mp (hi.trans zr),norm_eq_zero.mp (hj.trans zr),mul_zero]
  let f (a : K) := g a / (‖g a‖ : ℂ)
  have mf : Measurable f := mg.div mg.norm.complex_ofReal
  have bf (a) : ‖f a‖ ≤ 1 := by
    rw [show f a = g a / (‖g a‖ : ℂ) from rfl,norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
    exact div_le_one_of_le₀ le_rfl (norm_nonneg _)
  have nf : ∀ᵐ x ∂μ, ‖f (code x)‖ = 1 := by
    filter_upwards [hr] with x hx
    change ‖g (code x)‖ = r at hx
    unfold f
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),hx,div_self zr]
  have phase (p : PairTimes ι) (l : Slots ι) : ∃ c : Circle, ∀ᵐ x ∂μ,
      f (observed U code p x l) = (c : ℂ) * f (code x) := by
    have cm : Commute (useMap U l) (U k) := by cases l <;> exact co _ _
    obtain ⟨w,hw⟩ := common_eigen he (preserve hu l) cm (mg.comp hc) eg
    refine ⟨⟨(w : ℂ) ^ slot p l,mem_sphere_zero_iff_norm.mpr (by simp)⟩,?_⟩
    filter_upwards [hw (slot p l)] with x hx
    change g (observed U code p x l) = (w : ℂ) ^ slot p l * g (code x) at hx
    simp only [f,hx,norm_mul,norm_zpow,Circle.norm_coe,one_zpow,one_mul,
      mul_div_assoc]
  obtain ⟨c,hc'⟩ := occ.phase mf bf nf i j phase
  refine ⟨c,?_⟩
  filter_upwards [side i,side j,hc'] with y hi hj hy
  simp only [f,hi,hj,← mul_div_assoc] at hy
  exact (div_left_inj' (Complex.ofReal_ne_zero.mpr zr)).mp hy

private def readableAt {I A : Type} [MeasurableSpace A] (ν : Measure (I → A))
    (M : MeasurableSpace A) (j : I) : MeasurableSpace (I → A) where
  MeasurableSet' E := ∃ D, MeasurableSet[M] D ∧ ∀ᵐ y ∂ν, y ∈ E ↔ y j ∈ D
  measurableSet_empty := ⟨∅,M.measurableSet_empty,ae_of_all _ fun _ => Iff.rfl⟩
  measurableSet_compl := by
    rintro E ⟨D,hD,h⟩
    exact ⟨Dᶜ,hD.compl,h.mono fun _ h' => not_congr h'⟩
  measurableSet_iUnion := by
    intro E hE
    choose D hD h using hE
    refine ⟨⋃ n, D n,MeasurableSet.iUnion hD,?_⟩
    filter_upwards [ae_all_iff.mpr h] with y hy
    simp only [Set.mem_iUnion,hy]

/-- The field on all slots generated by the common Kronecker factors. -/
def allEigen {I : Type} (M : MeasurableSpace K) : MeasurableSpace (I → K) :=
  ⨆ i : I, MeasurableSpace.comap (fun y : I → K => y i) M

/-- Every event determined by the rotation coordinates of the entire tuple
is determined almost surely by the rotation coordinate of any one slot. -/
theorem Occurs.rotation_event (occ : Occurs q u (pointLaw hu hc) θ)
    (he : ∀ k, Ergodic (U k) μ) (co : ∀ i l, Commute (U i) (U l))
    {V : ι → Equiv.Perm K} (eq : ∀ k x, code (U k x) = V k (code x))
    {E : Set (Slots ι → K)} (hE : MeasurableSet[allEigen (eigenField (μ.map code) V)] E)
    (j : Slots ι) :
    ∃ D, MeasurableSet[eigenField (μ.map code) V] D ∧ ∀ᵐ y ∂θ.toMeasure, y ∈ E ↔ y j ∈ D := by
  have h : allEigen (eigenField (μ.map code) V) ≤
      readableAt θ.toMeasure (eigenField (μ.map code) V) j := by
    refine iSup_le fun i => ?_
    rw [eigenField]
    simp only [MeasurableSpace.comap_iSup]
    refine iSup_le fun k => iSup_le fun z => iSup_le fun v => iSup_le fun hv => ?_
    rintro _ ⟨_,⟨S,hS,rfl⟩,rfl⟩
    obtain ⟨c,hc'⟩ := occ.eigen_phase co (he k) (eq k) (Lp.stronglyMeasurable v).measurable hv i j
    have mv : Measurable[eigenField (μ.map code) V] v :=
      measurable_iff_comap_le.mpr (le_iSup_of_le k (le_iSup_of_le z
        (le_iSup_of_le v (le_iSup_of_le hv le_rfl))))
    refine ⟨(fun a => (c:ℂ) * v a) ⁻¹' S,(measurable_const.mul mv) hS,?_⟩
    filter_upwards [hc'] with y hy
    simp only [Set.mem_preimage,hy]
  exact h E hE


variable {V : ι → Equiv.Perm K} {d : K → ℕ → Bool}

theorem Occurs.rotation_code (occ : Occurs q u (pointLaw hu hc) θ)
    (he : ∀ k, Ergodic (U k) μ) (co : ∀ i l, Commute (U i) (U l))
    (eq : ∀ k x, code (U k x) = V k (code x))
    (hd : FactorCode (μ.map code) (eigenField (μ.map code) V) d) (i j : Slots ι) :
    ∃ φ : (ℕ → Bool) → ℕ → Bool, Measurable φ ∧
      ∀ᵐ y ∂θ.toMeasure, d (y i) = φ (d (y j)) := by
  refine hd.transfer (p := fun y : Slots ι → K => y i) (q := fun y : Slots ι → K => y j)
    ⟨measurable_pi_apply j,occ.marginal j⟩ ?_
  intro S hS
  exact occ.rotation_event he co eq (E := {y | y i ∈ S})
    (le_iSup (fun l => MeasurableSpace.comap (fun y : Slots ι → K => y l)
      (eigenField (μ.map code) V)) i _ ⟨S,hS,rfl⟩) j

/-- On the retained law the entire tuple of coded rotation coordinates
is a measurable function of the single code at any designated slot. -/
theorem Occurs.rotation_code_keep (occ : Occurs q u (pointLaw hu hc) θ)
    (he : ∀ k, Ergodic (U k) μ) (co : ∀ i l, Commute (U i) (U l))
    (eq : ∀ k x, code (U k x) = V k (code x))
    (hd : FactorCode (μ.map code) (eigenField (μ.map code) V) d)
    (s : Finset (Slots ι)) (j : s) :
    ∃ φ : (ℕ → Bool) → s → ℕ → Bool, Measurable φ ∧
      ∀ᵐ y ∂(Join.keep s θ).toMeasure, (fun i => d (y i)) = φ (d (y j)) := by
  choose φ mφ hφ using fun i : s => occ.rotation_code he co eq hd i.val j.val
  have m : Measurable d := hd.measurable.mono hd.le le_rfl
  have ev : Measurable (fun y : Slots ι → K => fun i : s => y i.val) :=
    measurable_pi_lambda _ fun _ => measurable_pi_apply _
  have mf : Measurable (fun a => fun i : s => φ i a) := measurable_pi_lambda _ mφ
  refine ⟨_,mf,?_⟩
  rw [Join.keep,ProbabilityMeasure.toMeasure_map]
  have m₁ : Measurable (fun y : s → K => fun i => d (y i)) :=
    measurable_pi_lambda _ fun _ => m.comp (measurable_pi_apply _)
  have m₂ : Measurable (fun y : s → K => fun i => φ i (d (y j))) :=
    mf.comp (m.comp (measurable_pi_apply j))
  apply (ae_map_iff ev.aemeasurable (m₁.stronglyMeasurable.measurableSet_eq_fun m₂.stronglyMeasurable)).mpr
  filter_upwards [ae_all_iff.mpr hφ] with y hy
  exact funext hy

end Dynamics.JointRotation.Join
