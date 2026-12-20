import Dynamics.FifthTransport

/-! # Groups of lines with a common occurrence profile

The parameter law below can be a restriction to a positive-measure event.
No parameter-independent enumeration of the exact tuples is assumed.
The key quantifier exchange is proved using the countable phase charts.
-/
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Classical InnerProductSpace ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation.Join

set_option maxHeartbeats 950000
set_option synthInstance.maxSize 1024

variable {K B I : Type} [MeasurableSpace K] {μ : Measure K} {f g : K → ℂ}

theorem LineEq.star (h : LineEq μ f g) :
    LineEq μ (fun x => conj (f x)) (fun x => conj (g x)) := by
  obtain ⟨z,hz,e⟩ := h
  refine ⟨conj z,by simp [hz],?_⟩
  filter_upwards [e] with x hx
  rw [hx,map_mul]

theorem LineEq.orth {a b : K → ℂ} (h : LineEq μ f a) (k : LineEq μ g b)
    (e : (∫ x, ⟪a x,b x⟫_ℂ ∂μ) = 0) : (∫ x, ⟪f x,g x⟫_ℂ ∂μ) = 0 := by
  obtain ⟨z,_,hz⟩ := h
  obtain ⟨w,_,hw⟩ := k
  calc
    _ = ∫ x, w * conj z * ⟪a x,b x⟫_ℂ ∂μ := by
      apply integral_congr_ae
      filter_upwards [hz,hw] with x h1 h2
      rw [h1,h2,RCLike.inner_apply,RCLike.inner_apply,map_mul]
      ring
    _ = 0 := by rw [integral_const_mul,e,mul_zero]

variable [Fintype I] [MeasurableSpace B] {ν : Measure B}
  {ρ : B → Measure (I → K)} {slot : B → I}

/-- One line in one slot, without choosing its other partners. -/
def Appears (σ : Measure (I → K)) (i : I) (μ : Measure K) (f : K → ℂ) : Prop :=
  ∃ a, ExactProduct σ a ∧ LineEq μ f (a i)

/-- The local line belongs to almost every exact list under the parameter law. -/
def CommonLine (ν : Measure B) (ρ : B → Measure (I → K)) (slot : B → I)
    (μ : Measure K) (f : K → ℂ) : Prop :=
  ∀ᵐ b ∂ν, Appears (ρ b) (slot b) μ f

namespace CommonLine

theorem congr (h : CommonLine ν ρ slot μ f) (e : LineEq μ f g) :
    CommonLine ν ρ slot μ g := by
  filter_upwards [h] with b hb
  obtain ⟨a,ha,ea⟩ := hb
  exact ⟨a,ha,e.symm.trans ea⟩

theorem mul (h : CommonLine ν ρ slot μ f) (k : CommonLine ν ρ slot μ g) :
    CommonLine ν ρ slot μ (fun x => f x * g x) := by
  filter_upwards [h,k] with b hb kb
  obtain ⟨a,ha,ea⟩ := hb
  obtain ⟨c,hc,ec⟩ := kb
  exact ⟨_,ha.mul hc,ea.mul ec⟩

theorem star (h : CommonLine ν ρ slot μ f) :
    CommonLine ν ρ slot μ (fun x => conj (f x)) := by
  filter_upwards [h] with b hb
  obtain ⟨a,ha,ea⟩ := hb
  exact ⟨_,ha.star,ea.star⟩

theorem one : CommonLine ν ρ slot μ (fun _ => 1) :=
  ae_of_all _ fun _ => ⟨fun _ _ => 1,
    ⟨fun _ => measurable_const,fun _ _ => norm_one,1,norm_one,by simp⟩,LineEq.refl⟩

variable [NeZero ν]

/-- Only local orthogonality up to phase is needed. -/
def Dichotomy (ν : Measure B) (ρ : B → Measure (I → K)) (slot : B → I)
    (μ : Measure K) : Prop :=
  ∀ᵐ b ∂ν, ∀ a c, ExactProduct (ρ b) a → ExactProduct (ρ b) c →
    (∫ x, ⟪a (slot b) x,c (slot b) x⟫_ℂ ∂μ) = 0 ∨
      LineEq μ (c (slot b)) (a (slot b))

theorem compare (hd : Dichotomy ν ρ slot μ)
    (h : CommonLine ν ρ slot μ f) (k : CommonLine ν ρ slot μ g) :
    (∫ x, ⟪f x,g x⟫_ℂ ∂μ) = 0 ∨ LineEq μ g f := by
  obtain ⟨b,hb,⟨a,ha,ea⟩,⟨c,hc,ec⟩⟩ := (hd.and (h.and k)).exists
  exact (hb _ _ ha hc).imp (ea.orth ec) (fun e => ec.trans (e.trans ea.symm))

variable [IsProbabilityMeasure μ] [StandardBorelSpace K]

/-- Almost every parameter realizes all common lines simultaneously.
No union over uncountably many exceptional sets is taken. -/
theorem simultaneous (hd : Dichotomy ν ρ slot μ) :
    ∀ᵐ b ∂ν, ∀ f, CommonLine ν ρ slot μ f → Appears (ρ b) (slot b) μ f := by
  obtain ⟨F,hF,dense⟩ := exists_dense_tests K
  let H (n : ℕ) (u : K → ℂ) := Measurable u ∧ (∀ x, ‖u x‖ = 1) ∧
    CommonLine ν ρ slot μ u ∧ PhaseChart μ F n u
  have step (n : ℕ) : ∀ᵐ b ∂ν, ∀ u, H n u → Appears (ρ b) (slot b) μ u := by
    by_cases ex : ∃ u, H n u
    · obtain ⟨v,mv,uv,hv,cv⟩ := ex
      filter_upwards [hv] with b hb u hu
      obtain ⟨a,ha,ea⟩ := hb
      obtain ⟨mu,uu,h,c⟩ := hu
      have e := phaseChart_unique hF mu uu mv uv c cv (compare hd h hv)
      exact ⟨a,ha,(LineEq.of_ae e).trans ea⟩
    · exact ae_of_all _ fun _ u hu => (ex ⟨u,hu⟩).elim
  filter_upwards [ae_all_iff.mpr step] with b hb f hf
  obtain ⟨p,a,ha,ea⟩ := hf.exists
  obtain ⟨n,z,hz,hc⟩ := phaseChart_exists hF (dense μ) (ha.1 (slot p)) (ha.2.1 (slot p))
  let g (x : K) := z * a (slot p) x
  have eg : LineEq μ g (a (slot p)) := ⟨z,hz,ae_of_all _ fun _ => rfl⟩
  have link := ea.trans eg.symm
  obtain ⟨c,ec,h⟩ := hb n g ⟨measurable_const.mul (ha.1 (slot p)),
    fun x => by simp [g,norm_mul,hz,ha.2.1],hf.congr link,hc⟩
  exact ⟨c,ec,link.trans h⟩

end CommonLine

namespace Atlas

variable {σ : Measure (I → K)} {η : I → Measure K}
    {χ : I → Option (I → ℕ) → K → ℂ}
    (A : Atlas σ η χ) [Nonempty I] [∀ i, IsProbabilityMeasure (η i)]

include A in
theorem dichotomy (i : I) {a c : I → K → ℂ}
    (ha : ExactProduct σ a) (hc : ExactProduct σ c) :
    (∫ x, ⟪a i x,c i x⟫_ℂ ∂η i) = 0 ∨ LineEq (η i) (c i) (a i) := by
  obtain ⟨j,hj⟩ := A.realise ha
  obtain ⟨l,hl⟩ := A.realise hc
  by_cases h : j = l
  · subst l
    exact Or.inr ((hl i).trans (hj i).symm)
  · exact Or.inl ((hj i).orth (hl i) (A.orth_rep i h))

/-- Labels with full occurrence for a law of parameters form a subgroup
inside any list, even if the list itself is chosen on an exceptional fibre. -/
def profile (i : I) (ν : Measure B) (ρ : B → Measure (I → K)) (slot : B → I) :
    AddSubgroup A.Label where
  carrier := {l | CommonLine ν ρ slot (η i) (A.rep l i)}
  zero_mem' := CommonLine.one.congr (LineEq.of_ae (A.unit i).symm)
  add_mem' := fun {j l} hj hl => (CommonLine.mul hj hl).congr (A.mul i j l)
  neg_mem' := fun {j} hj => (CommonLine.star hj).congr (A.conj_rep i j)

theorem profile_iff (i : I)
    (h : ∀ f, CommonLine ν ρ slot (η i) f → Appears σ i (η i) f) :
    CommonLine ν ρ slot (η i) f ↔
      ∃ l : A.profile i ν ρ slot, LineEq (η i) f (A.rep l.val i) := by
  constructor
  · intro hf
    obtain ⟨a,ha,ea⟩ := h f hf
    obtain ⟨l,hl⟩ := A.realise ha
    have e := ea.trans (hl i)
    exact ⟨⟨l,hf.congr e⟩,e⟩
  · rintro ⟨l,hl⟩
    exact CommonLine.congr l.property hl.symm

/-- With identical occurrence profiles at the two endpoints of each
matched tuple, the partner identification restricts to an isomorphism. -/
theorem match_profiles (i j : I)
    {C : Type} [MeasurableSpace C] {ν' : Measure C} {ρ' : C → Measure (I → K)}
    {slot' : C → I}
    (h : ∀ l, CommonLine ν ρ slot (η i) (A.rep l i) ↔
      CommonLine ν' ρ' slot' (η j) (A.rep l j)) :
    ∃ e : A.profile i ν ρ slot ≃+ A.profile j ν' ρ' slot', ∀ n, (e n).val = n.val := by
  exact ⟨{
    toFun := fun l => ⟨l.val,(h l.val).mp l.property⟩
    invFun := fun l => ⟨l.val,(h l.val).mpr l.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
  },fun _ => rfl⟩

end Atlas

namespace CommonLine

variable [Nonempty I] [NeZero ν] [IsProbabilityMeasure μ] [StandardBorelSpace K]
  {η : B → I → Measure K} [∀ b i, IsProbabilityMeasure (η b i)]
  {χ : B → I → Option (I → ℕ) → K → ℂ}

/-- For typical parameters, the full common group is realized as a
subgroup of that parameter's list. The slot may vary with the parameter. -/
theorem realised (side : ∀ᵐ b ∂ν, η b (slot b) = μ)
    (lists : ∀ᵐ b ∂ν, Atlas (ρ b) (η b) (χ b)) :
    ∀ᵐ b ∂ν, ∃ A : Atlas (ρ b) (η b) (χ b), ∀ f, CommonLine ν ρ slot μ f ↔
      ∃ l : A.profile (slot b) ν ρ slot, LineEq μ f (A.rep l.val (slot b)) := by
  have hd : Dichotomy ν ρ slot μ := by
    filter_upwards [side,lists] with b he A a c ha hc
    rw [← he]
    exact A.dichotomy _ ha hc
  filter_upwards [side,lists,simultaneous hd] with b he A h
  refine ⟨A,fun f => ?_⟩
  rw [← he] at h ⊢
  exact A.profile_iff _ h

end CommonLine

end Dynamics.JointRotation.Join
