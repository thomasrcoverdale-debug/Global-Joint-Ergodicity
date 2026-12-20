import Dynamics.SixthDichotomy

/-! # Comparison of two exact products sharing a cell, without a choice of phase -/
open MeasureTheory ProbabilityTheory Filter Finset ContinuousLinearMap
open scoped Classical InnerProductSpace InnerProduct ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation.Join
open Plane
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 1300000

variable {I J K : Type} [Fintype I] [Fintype J] [MeasurableSpace K]
    {ρ : Measure (I → K)} {σ : Measure (J → K)} {ν : Measure K}
    {η : I → Measure K} {θ : J → Measure K} {i : I} {j : J} [IsProbabilityMeasure ν]
    {f g : K → ℂ}

theorem Appears.vector (h : Appears ρ i ν f) :
    ∃ v : Lp ℂ 2 ν, ⇑v =ᵐ[ν] f := by
  obtain ⟨a,ha,z,hz,e⟩ := h
  have m : MemLp (fun x => z * a i x) 2 ν := by
    apply MemLp.of_bound (measurable_const.mul (ha.1 i)).aestronglyMeasurable 1
    exact ae_of_all _ fun x => by simp [norm_mul,hz,ha.2.1]
  exact ⟨m.toLp _,m.coeFn_toLp.trans (e.mono fun _ hx => hx.symm)⟩

omit [IsProbabilityMeasure ν] in
theorem slotExact_dichotomy_of_appears {u : Lp ℂ 2 ν} (eu : ⇑u =ᵐ[ν] f)
    (h : (Appears σ j ν ⇑u ∧ slotActive σ ν j u = u) ∨
         (¬ Appears σ j ν ⇑u ∧ slotActive σ ν j u = 0)) :
    (Appears σ j ν f ∧ slotActive σ ν j u = u) ∨
    (¬ Appears σ j ν f ∧ slotActive σ ν j u = 0) := by
  rcases h with ⟨a,b⟩|⟨a,b⟩
  · exact Or.inl ⟨a.congr (LineEq.of_ae eu),b⟩
  · exact Or.inr ⟨fun c => a (c.congr (LineEq.of_ae eu.symm)),b⟩

/-- If a generator is absent, orthogonality holds against every generator of
the other list. If it occurs, apply the same-law partner theorem there. -/
theorem Appears.cross [IsProbabilityMeasure σ] [∀ k, IsProbabilityMeasure (θ k)]
    (hk : 3 ≤ Fintype.card J)
    (marg : ∀ k, MeasurePreserving (fun y : J → K => y k) σ (θ k))
    (proper : ∀ s : Finset J, s ≠ univ →
      σ.map (fun y => fun k : s => y k.val) = Measure.pi (fun k : s => θ k.val))
    (col : MeasurePreserving (fun y => y j) σ ν)
    (dec : ∃ u : Lp ℂ 2 ν, ⇑u =ᵐ[ν] f ∧
      ((Appears σ j ν f ∧ slotActive σ ν j u = u) ∨
      (¬ Appears σ j ν f ∧ slotActive σ ν j u = 0)))
    (hg : Appears σ j ν g) :
    (∫ x, ⟪f x,g x⟫_ℂ ∂ν) = 0 ∨ LineEq ν g f := by
  obtain ⟨u,eu,h⟩ := dec
  rcases h with ⟨⟨a,ha,ea⟩,_⟩ | ⟨_,zero⟩
  · obtain ⟨b,hb,eb⟩ := hg
    have e : θ j = ν := (marg j).map_eq.symm.trans col.map_eq
    rcases ha.partners hb hk marg proper with h|h
    · have orth := h j
      rw [e] at orth
      exact Or.inl (ea.orth eb orth)
    · have same : LineEq (θ j) (b j) (a j) := h j
      rw [e] at same
      exact Or.inr (eb.trans (same.trans ea.symm))
  · obtain ⟨v,ev⟩ := hg.vector
    have fix := slotActive_exact col v (slotExact_of_appears (hg.congr (LineEq.of_ae ev.symm)))
    have orth : ⟪u,v⟫_ℂ = 0 := by
      rw [← fix,← adjoint_inner_left,(slotActive_projection col).1,zero,inner_zero_left]
    left
    rw [L2.inner_def] at orth
    exact (LineEq.of_ae eu.symm).orth (LineEq.of_ae ev.symm) orth

end Dynamics.JointRotation.Join
