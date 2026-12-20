import Dynamics.EightWeakHilbert

/-! # Ordered differences, product and joint averages with signed exponents

The summand indexed by n corresponds to the positive integer n+1.
The product and difference tests quantify over the entire Hilbert space.
The joint test uses actual L∞ classes. -/
open MeasureTheory Filter Topology Finset
open scoped Classical InnerProductSpace ENNReal
noncomputable section
namespace Dynamics.ThreeDot
open Dynamics.JointRotation Dynamics.JointRotation.Convergence
set_option maxHeartbeats 1200000

def time (n : ℕ) : ℤ := ⌊Real.logb 2 ((n:ℝ)+1)⌋

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {U V : Equiv.Perm X}

/-- Weak convergence to the constant projection. -/
def WeakTest (μ : Measure X) (S : ℕ → Equiv.Perm X) : Prop :=
  ∀ f g : Lp ℂ 2 μ, Tendsto (fun N : ℕ =>
    ⟪g,(N:ℝ)⁻¹ • ∑ n ∈ range N, element μ (fun x => f (S n x))⟫_ℂ) atTop
    (𝓝 ⟪g,element μ (fun _ => ∫ x, f x ∂μ)⟫_ℂ)

omit [MeasurableSpace X] in
theorem pow_time (U : Equiv.Perm X) (n : ℕ) : U ^ time n = U ^ (Nat.log 2 (n+1)) := by
  rw [time,← time_floor,zpow_natCast]

theorem WeakL2.test (a : WeakL2 μ U) :
    WeakTest μ (fun n => U ^ time n) := by
  unfold WeakTest
  simp_rw [pow_time]
  exact a

theorem WeakL2.difference (a : WeakL2 μ (U * V⁻¹)) (c : Commute U V) :
    WeakTest μ (fun n => U ^ time n * V ^ (-time n)) := by
  have eq : (fun n => U ^ time n * V ^ (-time n)) = (fun n => (U * V⁻¹) ^ time n) := by
    funext n
    rw [zpow_neg,pow_time,pow_time,pow_time,c.inv_right.mul_pow,inv_pow]
  rw [eq]
  exact a.test

omit [MeasurableSpace X] in
theorem power_prodCongr (U V : Equiv.Perm X) (k : ℕ) :
    (U.prodCongr V : Equiv.Perm (X × X)) ^ k = (U ^ k).prodCongr (V ^ k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ,ih,pow_succ,pow_succ]
    rfl

theorem WeakL2.product (a : WeakL2 (μ.prod μ) (U.prodCongr V)) :
    WeakTest (μ.prod μ) (fun n => (U ^ time n).prodCongr (V ^ time n)) := by
  have eq : (fun n => (U ^ time n).prodCongr (V ^ time n)) =
      (fun n => (U.prodCongr V : Equiv.Perm (X × X)) ^ time n) := by
    funext n
    rw [pow_time,pow_time,pow_time,power_prodCongr]
  rw [eq]
  exact a.test

def joint (μ : Measure X) (U V : Equiv.Perm X) (f g : Lp ℂ ∞ μ) (N : ℕ) : Lp ℂ 2 μ :=
  (N:ℝ)⁻¹ • ∑ n ∈ range N, element μ
    (fun x => f ((U ^ time n) x) * g ((V ^ time n) x))

def WJ (μ : Measure X) (U V : Equiv.Perm X) : Prop :=
  ∀ f g : Lp ℂ ∞ μ, ∀ w : Lp ℂ 2 μ,
    Tendsto (fun N => ⟪w,joint μ U V f g N⟫_ℂ) atTop
      (𝓝 ⟪w,element μ (fun _ => (∫ x, f x ∂μ) * (∫ x, g x ∂μ))⟫_ℂ)

theorem same_element {f g : X → ℂ} (e : f =ᵐ[μ] g) (hg : MemLp g 2 μ) :
    element μ f = element μ g := by
  have hf := hg.ae_eq e.symm
  rw [element,element,dif_pos hf,dif_pos hg]
  exact Lp.ext (hf.coeFn_toLp.trans (e.trans hg.coeFn_toLp.symm))

variable [IsProbabilityMeasure μ] {h : X → ℂ}

theorem Example.as_class (a : Example μ U V h) :
    ∃ f : Lp ℂ ∞ μ, f =ᵐ[μ] h ∧ joint μ U V f f = average (pairOrbit μ U V h) := by
  have m := memLp_top_of_bound (μ := μ) a.meas.aestronglyMeasurable 1
    (ae_of_all _ fun x => (a.unit x).le)
  let f := m.toLp h
  refine ⟨f,m.coeFn_toLp,?_⟩
  funext N
  simp only [joint,pow_time,average,logSum,pairOrbit]
  congr 1
  apply sum_congr rfl
  intro n _
  let k := Nat.log 2 (n+1)
  have u : MeasurePreserving ⇑(U ^ k) μ μ := by
    rw [Equiv.Perm.coe_pow]
    exact a.presU.iterate k
  have v : MeasurePreserving ⇑(V ^ k) μ μ := by
    rw [Equiv.Perm.coe_pow]
    exact a.presV.iterate k
  apply same_element
  · filter_upwards [u.quasiMeasurePreserving.ae m.coeFn_toLp,
      v.quasiMeasurePreserving.ae m.coeFn_toLp] with x hx hy
    exact congrArg₂ (· * ·) hx hy
  · apply MemLp.of_bound ((a.meas.comp u.measurable).mul
      (a.meas.comp v.measurable)).aestronglyMeasurable 1
    filter_upwards with x
    simp [norm_mul,a.unit]

theorem Example.no_joint_limit (a : Example μ U V h) :
    ∃ f : Lp ℂ ∞ μ, f =ᵐ[μ] h ∧
      ¬ ∃ w : Lp ℂ 2 μ, ∀ g : Lp ℂ 2 μ,
        Tendsto (fun N => ⟪g,joint μ U V f f N⟫_ℂ) atTop (𝓝 ⟪g,w⟫_ℂ) := by
  obtain ⟨f,hf,eq⟩ := a.as_class
  exact ⟨f,hf,by rw [eq]; exact a.no_weak_limit⟩

theorem Example.not_WJ (a : Example μ U V h) : ¬ WJ μ U V := by
  intro wj
  obtain ⟨f,_,nf⟩ := a.no_joint_limit
  exact nf ⟨_,wj f f⟩

/-- Strong convergence to the constant projection on bounded inputs. -/
def StrongTest (μ : Measure X) (S : ℕ → Equiv.Perm X) : Prop :=
  ∀ f : Lp ℂ ∞ μ,
    Tendsto (fun N : ℕ => (N:ℝ)⁻¹ • ∑ n ∈ range N, element μ (fun x => f (S n x)))
      atTop (𝓝 (element μ (fun _ => ∫ x, f x ∂μ)))

theorem StrongTest.strong (p : MeasurePreserving U μ μ)
    (s : StrongTest μ (fun n => U ^ time n)) : StrongErgodic μ U := by
  rintro f ⟨m,C,_,b⟩
  have e := memLp_top_of_bound (μ := μ) m.aestronglyMeasurable C (ae_of_all _ b)
  have lim := s (e.toLp f)
  have eq : ∫ x, e.toLp f x ∂μ = ∫ x, f x ∂μ := integral_congr_ae e.coeFn_toLp
  rw [eq] at lim
  apply lim.congr'
  filter_upwards with N
  simp only [pow_time,average,logSum]
  congr 1
  apply sum_congr rfl
  intro n _
  have u : MeasurePreserving ⇑(U ^ Nat.log 2 (n+1)) μ μ := by
    rw [Equiv.Perm.coe_pow]
    exact p.iterate _
  exact same_element (u.quasiMeasurePreserving.ae e.coeFn_toLp)
    ((MemLp.of_bound m.aestronglyMeasurable C (ae_of_all _ b)).comp_measurePreserving u)

theorem Example.not_SP (a : Example μ U V h) :
    ¬ StrongTest (μ.prod μ) (fun n => (U ^ time n).prodCongr (V ^ time n)) := by
  intro s
  apply a.not_strong_product
  apply StrongTest.strong (a.presU.prod a.presV)
  simp only [pow_time,power_prodCongr] at s ⊢
  exact s

end Dynamics.ThreeDot
