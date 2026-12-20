import Dynamics.FourthDictionary

/-!
# Multiplication and transport of the exact lines

At a regular value of the rotation tuple a single active index determines
all its partner lines. The additive group below is *derived* from the exact
products, including uniqueness of its multiplication from any one slot.
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Classical InnerProductSpace ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation.Join
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 1024

variable {I K : Type} [MeasurableSpace K]

def LineEq (μ : Measure K) (a b : K → ℂ) : Prop :=
  ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ᵐ x ∂μ, a x = c * b x

namespace LineEq
variable {μ ν : Measure K} {a b c d : K → ℂ}

theorem of_ae (h : a =ᵐ[μ] b) : LineEq μ a b :=
  ⟨1,norm_one,h.mono fun x hx => by rw [one_mul]; exact hx⟩

theorem refl : LineEq μ a a := of_ae EventuallyEq.rfl

theorem symm (h : LineEq μ a b) : LineEq μ b a := by
  obtain ⟨z,hz,e⟩ := h
  refine ⟨z⁻¹,by simp [hz],?_⟩
  have nz : z ≠ 0 := by intro eq; simp [eq] at hz
  filter_upwards [e] with x hx
  rw [hx,inv_mul_cancel_left₀ nz]

theorem trans (h : LineEq μ a b) (g : LineEq μ b c) : LineEq μ a c := by
  obtain ⟨z,hz,e⟩ := h
  obtain ⟨w,hw,f⟩ := g
  refine ⟨z*w,by simp [norm_mul,hz,hw],?_⟩
  filter_upwards [e,f] with x hx hy
  rw [hx,hy,mul_assoc]

theorem mul (h : LineEq μ a b) (g : LineEq μ c d) :
    LineEq μ (fun x => a x * c x) (fun x => b x * d x) := by
  obtain ⟨z,hz,e⟩ := h
  obtain ⟨w,hw,f⟩ := g
  refine ⟨z*w,by simp [norm_mul,hz,hw],?_⟩
  filter_upwards [e,f] with x hx hy
  rw [hx,hy,mul_mul_mul_comm]

theorem pull {T : K → K} (h : LineEq ν a b) (g : MeasurePreserving T μ ν) :
    LineEq μ (fun x => a (T x)) (fun x => b (T x)) := by
  obtain ⟨z,hz,e⟩ := h
  exact ⟨z,hz,g.quasiMeasurePreserving.ae e⟩

theorem overlap [IsProbabilityMeasure μ] (h : LineEq μ a b)
    (ha : ∀ x, ‖a x‖ = 1) : (∫ x, ⟪a x,b x⟫_ℂ ∂μ) ≠ 0 := by
  obtain ⟨z,hz,e⟩ := h.symm
  have eq : (∫ x, ⟪a x,b x⟫_ℂ ∂μ) = ∫ _x, z ∂μ := by
    apply integral_congr_ae
    filter_upwards [e] with x hx
    rw [hx,RCLike.inner_apply,mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,ha]
    norm_num
  rw [eq]
  have nz : z ≠ 0 := by intro he; simp [he] at hz
  simpa using nz
end LineEq

variable [Fintype I] {ρ σ : Measure (I → K)} {η θ : I → Measure K}
  {χ ψ : I → Option (I → ℕ) → K → ℂ}

theorem ExactProduct.mul {a b : I → K → ℂ} (ha : ExactProduct ρ a) (hb : ExactProduct ρ b) :
    ExactProduct ρ (fun i x => a i x * b i x) := by
  obtain ⟨ma,ua,z,hz,ea⟩ := ha
  obtain ⟨mb,ub,w,hw,eb⟩ := hb
  refine ⟨fun i => (ma i).mul (mb i), fun i x => by simp [norm_mul,ua,ub],
    z*w,by simp [norm_mul,hz,hw],?_⟩
  filter_upwards [ea,eb] with y ha hb
  rw [prod_mul_distrib,ha,hb]

theorem ExactProduct.star {a : I → K → ℂ} (ha : ExactProduct ρ a) :
    ExactProduct ρ (fun i x => conj (a i x)) := by
  obtain ⟨ma,ua,z,hz,ea⟩ := ha
  refine ⟨fun i => Complex.conjCLE.continuous.measurable.comp (ma i),
    fun i x => by simp [ua],conj z,by simp [hz],?_⟩
  filter_upwards [ea] with y hy
  rw [← map_prod,hy]

/-- A pointwise consequence of the list. No multiplication or
transport data are included. -/
structure Atlas (ρ : Measure (I → K)) (η : I → Measure K)
    (χ : I → Option (I → ℕ) → K → ℂ) : Prop where
  identity : ∀ i, χ i none = fun _ => 1
  orth : ∀ i j l, j ≠ l → (∫ x, ⟪χ i j x,χ i l x⟫_ℂ ∂η i) = 0
  split : ∀ n, (∀ i, χ i n =ᵐ[η i] 0) ∨
    ∃ b, ExactProduct ρ b ∧ ∀ i, χ i n =ᵐ[η i] b i
  covers : ∀ a, ExactProduct ρ a → ∃ n, ∀ i, LineEq (η i) (a i) (χ i n)

theorem ExactList.atlas {m : Measure K} {k : ProbabilityMeasure (I → K)}
    {d : K → ℕ → Bool} {f : I → K → ℂ}
    {κ : Kernel (ℕ → Bool) K} {ξ : Kernel (I → ℕ → Bool) (I → K)}
    (L : ExactList k m d κ ξ χ) (R : RotationData k m d f κ ξ) :
    ∀ᵐ q ∂k.toMeasure.map (rotationTuple d), Atlas (ξ q) (fun i => κ (q i)) χ := by
  have h : ∀ᵐ q ∂k.toMeasure.map (rotationTuple d), ∀ i j l, j ≠ l →
      (∫ x, ⟪χ i j x,χ i l x⟫_ℂ ∂κ (q i)) = 0 := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
      ae_all_iff.mpr fun l => ?_
    by_cases e : j = l
    · exact ae_of_all _ fun _ hn => (hn e).elim
    · exact ((R.marginal i).quasiMeasurePreserving.ae (L.orth i j l e)).mono
        fun _ hh _ => hh
  filter_upwards [h,L.tuples] with q hq ht
  exact ⟨L.identity,hq,ht.1,ht.2⟩

namespace Atlas

def Live (ρ : Measure (I → K)) (η : I → Measure K)
    (χ : I → Option (I → ℕ) → K → ℂ) (n : Option (I → ℕ)) : Prop :=
  ∃ b, ExactProduct ρ b ∧ ∀ i, χ i n =ᵐ[η i] b i

def Label (_A : Atlas ρ η χ) := {n // Live ρ η χ n}

variable (A : Atlas ρ η χ)

instance : Countable (Label A) := by unfold Label; infer_instance

def index (l : Label A) : Option (I → ℕ) := l.val
def rep (l : Label A) : I → K → ℂ := l.property.choose

theorem exact_rep (l : Label A) : ExactProduct ρ (A.rep l) :=
  l.property.choose_spec.1

theorem agree (l : Label A) (i : I) : χ i (A.index l) =ᵐ[η i] A.rep l i :=
  l.property.choose_spec.2 i

instance : Zero (Label A) :=
  ⟨⟨none, fun _ _ => 1,
    ⟨fun _ => measurable_const,fun _ _ => norm_one,1,norm_one,by simp⟩,
    fun i => by rw [A.identity]⟩⟩

theorem unit (i : I) : A.rep 0 i =ᵐ[η i] fun _ => 1 := by
  have h : χ i none =ᵐ[η i] A.rep 0 i := A.agree 0 i
  rw [A.identity] at h
  exact h.symm

theorem orth_rep (i : I) {j l : Label A} (hne : j ≠ l) :
    (∫ x, ⟪A.rep j i x,A.rep l i x⟫_ℂ ∂η i) = 0 := by
  rw [← A.orth i (A.index j) (A.index l) (fun h => hne (Subtype.ext h))]
  apply integral_congr_ae
  filter_upwards [A.agree j i,A.agree l i] with x hx hy
  rw [hx,hy]

theorem center (i : I) {l : Label A} (hne : l ≠ 0) :
    (∫ x, A.rep l i x ∂η i) = 0 := by
  rw [← A.orth_rep i (Ne.symm hne)]
  apply integral_congr_ae
  filter_upwards [A.unit i] with x hx
  simp [hx,RCLike.inner_apply]

variable [∀ i, IsProbabilityMeasure (η i)]

theorem unique (i : I) {j l : Label A} (h : LineEq (η i) (A.rep j i) (A.rep l i)) :
    j = l := by
  by_contra hne
  exact h.overlap ((A.exact_rep j).2.1 i) (A.orth_rep i hne)

variable [Nonempty I]

theorem realise {a : I → K → ℂ} (ha : ExactProduct ρ a) :
    ∃ l : Label A, ∀ i, LineEq (η i) (a i) (A.rep l i) := by
  obtain ⟨n,hn⟩ := A.covers a ha
  rcases A.split n with h0|hl
  · let i := Classical.arbitrary I
    obtain ⟨z,_,e⟩ := hn i
    obtain ⟨x,hx,hy⟩ := (e.and (h0 i)).exists
    have hu := ha.2.1 i x
    simp [hx,hy] at hu
  · exact ⟨⟨n,hl⟩, fun i => (hn i).trans (.of_ae (A.agree ⟨n,hl⟩ i))⟩

instance : Add (Label A) :=
  ⟨fun j l => (A.realise ((A.exact_rep j).mul (A.exact_rep l))).choose⟩

instance : Neg (Label A) :=
  ⟨fun j => (A.realise (A.exact_rep j).star).choose⟩

theorem mul (i : I) (j l : Label A) :
    LineEq (η i) (fun x => A.rep j i x * A.rep l i x) (A.rep (j + l) i) :=
  (A.realise ((A.exact_rep j).mul (A.exact_rep l))).choose_spec i

theorem conj_rep (i : I) (j : Label A) :
    LineEq (η i) (fun x => conj (A.rep j i x)) (A.rep (-j) i) :=
  (A.realise (A.exact_rep j).star).choose_spec i

private theorem assoc (j l n : Label A) : j + l + n = j + (l + n) := by
  let i := Classical.arbitrary I
  apply A.unique i
  refine (A.mul i (j+l) n).symm.trans ?_
  refine ((A.mul i j l).symm.mul (.refl (a := A.rep n i))).trans ?_
  refine LineEq.trans (.of_ae (ae_of_all _ fun x =>
    mul_assoc (A.rep j i x) (A.rep l i x) (A.rep n i x))) ?_
  exact (LineEq.refl.mul (A.mul i l n)).trans (A.mul i j (l+n))

private theorem comm (j l : Label A) : j + l = l + j := by
  let i := Classical.arbitrary I
  apply A.unique i
  refine (A.mul i j l).symm.trans ?_
  exact (LineEq.of_ae (ae_of_all _ fun x => mul_comm _ _)).trans (A.mul i l j)

private theorem zero_left (j : Label A) : 0 + j = j := by
  let i := Classical.arbitrary I
  apply A.unique i
  refine (A.mul i 0 j).symm.trans (.of_ae ?_)
  filter_upwards [A.unit i] with x hx
  rw [hx,one_mul]

private theorem inverse_left (j : Label A) : -j + j = 0 := by
  let i := Classical.arbitrary I
  apply A.unique i
  refine (A.mul i (-j) j).symm.trans ?_
  refine ((A.conj_rep i j).symm.mul (.refl (a := A.rep j i))).trans (.of_ae ?_)
  filter_upwards [A.unit i] with x hx
  rw [hx,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,(A.exact_rep j).2.1]
  norm_num

instance : AddCommGroup (Label A) where
  add_assoc := A.assoc
  add_comm := A.comm
  zero_add := A.zero_left
  add_zero a := (A.comm a 0).trans (A.zero_left a)
  neg_add_cancel := A.inverse_left
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- A single local coefficient reads off the product relation for all partners. -/
theorem sum_iff (i : I) (j l n : Label A) :
    j + l = n ↔ (∫ x, ⟪χ i (A.index j) x * χ i (A.index l) x,
      χ i (A.index n) x⟫_ℂ ∂η i) ≠ 0 := by
  have eq : (∫ x, ⟪χ i (A.index j) x * χ i (A.index l) x,
      χ i (A.index n) x⟫_ℂ ∂η i) = (∫ x, ⟪A.rep j i x * A.rep l i x,
      A.rep n i x⟫_ℂ ∂η i) := by
    apply integral_congr_ae
    filter_upwards [A.agree j i,A.agree l i,A.agree n i] with x hx hy hz
    rw [hx,hy,hz]
  rw [eq]
  constructor
  · rintro rfl
    exact (A.mul i j l).overlap (((A.exact_rep j).mul (A.exact_rep l)).2.1 i)
  · intro h
    by_contra hne
    apply h
    obtain ⟨z,_,e⟩ := A.mul i j l
    calc
      _ = ∫ x, conj z * ⟪A.rep (j+l) i x,A.rep n i x⟫_ℂ ∂η i := by
        apply integral_congr_ae
        filter_upwards [e] with x hx
        rw [hx,RCLike.inner_apply,RCLike.inner_apply,map_mul]
        ring
      _ = 0 := by rw [integral_const_mul,A.orth_rep i hne,mul_zero]

variable (B : Atlas σ θ ψ) [∀ i, IsProbabilityMeasure (θ i)]

/-- A coordinatewise isomorphism of two conditional laws transports the
*whole* partner tuple by one uniquely determined isomorphism of groups. -/
theorem transport (T : I → K ≃ᵐ K)
    (h : MeasurePreserving (fun y i => T i (y i)) ρ σ)
    (hη : ∀ i, MeasurePreserving (T i) (η i) (θ i)) :
    ∃ e : Label A ≃+ Label B, ∀ j i,
      LineEq (η i) (fun x => B.rep (e j) i (T i x)) (A.rep j i) := by
  have ih : MeasurePreserving (fun y i => (T i).symm (y i)) σ ρ :=
    MeasurePreserving.symm (MeasurableEquiv.piCongrRight (π := fun _ : I => K)
      (π' := fun _ => K) T) h
  have build (j : Label A) : ∃ l : Label B, ∀ i,
      LineEq (η i) (fun x => B.rep l i (T i x)) (A.rep j i) := by
    obtain ⟨mj,uj,z,hz,ej⟩ := A.exact_rep j
    have ex : ExactProduct σ (fun i x => A.rep j i ((T i).symm x)) :=
      ⟨fun i => (mj i).comp (T i).symm.measurable,fun i _ => uj i _,z,hz,
        ih.quasiMeasurePreserving.ae ej⟩
    obtain ⟨l,hl⟩ := B.realise ex
    refine ⟨l,fun i => ?_⟩
    simpa only [MeasurableEquiv.symm_apply_apply] using ((hl i).symm.pull (hη i))
  choose e he using build
  have uniq (j l : Label B) (i : I) (hh : LineEq (η i)
      (fun x => B.rep j i (T i x)) (fun x => B.rep l i (T i x))) : j = l := by
    apply B.unique i
    simpa only [MeasurableEquiv.apply_symm_apply] using
      (hh.pull (MeasurePreserving.symm (T i) (hη i)))
  let i := Classical.arbitrary I
  have inj : Function.Injective e := by
    intro j l eq
    have hj := he j i
    rw [eq] at hj
    exact A.unique i (hj.symm.trans (he l i))
  have surj : Function.Surjective e := by
    intro l
    obtain ⟨ml,ul,z,hz,el⟩ := B.exact_rep l
    have ex : ExactProduct ρ (fun i x => B.rep l i (T i x)) :=
      ⟨fun i => (ml i).comp (T i).measurable,fun i _ => ul i _,z,hz,
        h.quasiMeasurePreserving.ae el⟩
    obtain ⟨j,hj⟩ := A.realise ex
    exact ⟨j,uniq _ _ i ((he j i).trans (hj i).symm)⟩
  have hadd : ∀ j l, e (j+l) = e j + e l := by
    intro j l
    apply uniq _ _ i
    exact (he (j+l) i).trans ((A.mul i j l).symm.trans
      (((he j i).symm.mul (he l i).symm).trans ((B.mul i (e j) (e l)).pull (hη i))))
  exact ⟨⟨Equiv.ofBijective e ⟨inj,surj⟩,hadd⟩,he⟩

/-- The group correspondence is already determined by one given slot. -/
theorem transport_unique (T : K → K) (i : I)
    (e g : Label A ≃+ Label B) (he : ∀ j, LineEq (η i)
      (fun x => B.rep (e j) i (T x)) (A.rep j i))
    (hg : ∀ j, LineEq (η i) (fun x => B.rep (g j) i (T x)) (A.rep j i)) : e = g := by
  ext j
  let l := e.symm (g j)
  have el : e l = g j := e.apply_symm_apply _
  have hl := he l
  rw [el] at hl
  exact (congrArg e (A.unique i ((hg j).symm.trans hl))).trans el

omit [Nonempty I] in
theorem active_iff (i : I) (n : Option (I → ℕ)) :
    (∃ l, A.index l = n) ↔ (∫ x, ⟪χ i n x,χ i n x⟫_ℂ ∂η i) ≠ 0 := by
  constructor
  · rintro ⟨l,rfl⟩
    have eq : (∫ x, ⟪χ i (A.index l) x,χ i (A.index l) x⟫_ℂ ∂η i) =
        (∫ x, ⟪A.rep l i x,A.rep l i x⟫_ℂ ∂η i) := by
      apply integral_congr_ae
      filter_upwards [A.agree l i] with x hx
      rw [hx]
    rw [eq]
    exact LineEq.refl.overlap ((A.exact_rep l).2.1 i)
  · intro h
    rcases A.split n with h0|hl
    · apply (h _).elim
      apply integral_eq_zero_of_ae
      filter_upwards [h0 i] with x hx
      simp [hx]
    · exact ⟨⟨n,hl⟩,rfl⟩

end Atlas

variable {m : Measure K} {k : ProbabilityMeasure (I → K)}
    {d : K → ℕ → Bool} {f : I → K → ℂ}
    {κ : Kernel (ℕ → Bool) K} {ξ : Kernel (I → ℕ → Bool) (I → K)}
    [IsMarkovKernel κ] [IsMarkovKernel ξ]

omit [IsMarkovKernel κ] [IsMarkovKernel ξ] in
/-- Local measurable tests for the active indices and their addition table. -/
theorem ExactList.tests (L : ExactList k m d κ ξ χ) (i : I) (j l n : Option (I → ℕ)) :
    MeasurableSet {t | (∫ x, ⟪χ i n x,χ i n x⟫_ℂ ∂κ t) ≠ 0} ∧
    MeasurableSet {t | (∫ x, ⟪χ i j x * χ i l x,χ i n x⟫_ℂ ∂κ t) ≠ 0} := by
  have test (a : K → ℂ) (ha : Measurable a) :
      MeasurableSet {t | (∫ x, ⟪a x,χ i n x⟫_ℂ ∂κ t) ≠ 0} := by
    have hm : Measurable fun x => ⟪a x,χ i n x⟫_ℂ := by
      simp only [RCLike.inner_apply]
      exact (L.bounded i n).1.mul (Complex.conjCLE.continuous.measurable.comp ha)
    exact (measurableSet_eq_fun (hm.stronglyMeasurable.integral_kernel
      (κ := κ)).measurable measurable_const).compl
  exact ⟨test _ (L.bounded i n).1,test _ ((L.bounded i j).1.mul (L.bounded i l).1)⟩

/-- Transport on the original conditional rotation laws, under a symmetry of
the underlying law whose action on the rotation factor is invertible a.e. -/
theorem ExactList.carries [Nonempty I] [Nonempty K] [StandardBorelSpace K]
    (L : ExactList k m d κ ξ χ) (R : RotationData k m d f κ ξ)
    (T : I → K ≃ᵐ K) (hT : MeasurePreserving (fun y i => T i (y i)) k.toMeasure k.toMeasure)
    (W V : (I → ℕ → Bool) → I → ℕ → Bool) (hW : Measurable W) (hV : Measurable V)
    (fw : ∀ᵐ y ∂k.toMeasure, rotationTuple d (fun i => T i (y i)) = W (rotationTuple d y))
    (bw : ∀ᵐ y ∂k.toMeasure, rotationTuple d y = V (rotationTuple d (fun i => T i (y i)))) :
    ∀ᵐ q ∂k.toMeasure.map (rotationTuple d),
      (∀ i, MeasurePreserving (T i) (κ (q i)) (κ (W q i))) ∧
      ∃ (A : Atlas (ξ q) (fun i => κ (q i)) χ)
        (B : Atlas (ξ (W q)) (fun i => κ (W q i)) χ)
        (e : A.Label ≃+ B.Label), ∀ j i,
          LineEq (κ (q i)) (fun x => B.rep (e j) i (T i x)) (A.rep j i) := by
  have mp := rotationTuple.meas (I := I) R.measurable
  haveI := isProbabilityMeasure_map (μ := k.toMeasure) mp.aemeasurable
  have h := cells.side mp hT hW mp fw
  have eq : ξ =ᵐ[k.toMeasure.map (rotationTuple d)] cells k.toMeasure (rotationTuple d) :=
    Kernel.ae_eq_of_compProd_eq (Eq.trans R.fullGraph.symm (cells.graph mp))
  have g := cells.of_link mp hT hW mp fw ⟨V,hV,bw⟩
  have good := ((L.atlas R).and R.regular).and eq
  filter_upwards [g,good,h.quasiMeasurePreserving.ae good]
    with q hg hq hr
  rw [← hq.2,← hr.2] at hg
  have shift (i : I) : MeasurePreserving (T i) (κ (q i)) (κ (W q i)) := by
    refine ⟨(T i).measurable,?_⟩
    rw [← (hq.1.2.2.1 i).map_eq,Measure.map_map (T i).measurable (measurable_pi_apply i)]
    exact ((hr.1.2.2.1 i).comp hg).map_eq
  exact ⟨shift,hq.1.1,hr.1.1,hq.1.1.transport hr.1.1 T hg shift⟩

end Dynamics.JointRotation.Join
