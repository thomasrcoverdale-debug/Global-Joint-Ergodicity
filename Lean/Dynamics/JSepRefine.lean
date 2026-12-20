import Dynamics.JSepBlocks

namespace Dynamics.Joint
open scoped Classical
noncomputable section

open Finset
variable {G A S : Type} [Group G] [Group A] [Group S]

theorem refine_card [Fintype G] [Fintype A] (f : G →* A) (hf : Function.Surjective f)
    (t : Finset A) {H C : ℕ} (b : H * t.card ≤ C * Fintype.card A) :
    ∃ u : Finset G, (∀ x, f x ∈ t → x ∈ u) ∧ H * u.card ≤ C * Fintype.card G := by
  let fib := fun a : A => univ.filter (fun g : G => f g = a)
  have e (a : A) : (fib a).card = (fib 1).card :=
    MonoidHom.card_fiber_eq_of_mem_range f (hf a) (hf 1)
  have hcard : Fintype.card A * (fib 1).card = Fintype.card G := by
    calc
      _ = ∑ a : A, (fib a).card := by simp only [e,sum_const,card_univ,smul_eq_mul]
      _ = _ := by
        simpa [fib] using (card_eq_sum_card_fiberwise (s:=univ) (t:=univ)
          (f:=fun x : G => f x) (fun _ _ => mem_univ _)).symm
  refine ⟨t.biUnion fib,fun x hx => mem_biUnion.mpr ⟨_,hx,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩,?_⟩
  calc
    _ ≤ H * ∑ a ∈ t, (fib a).card := Nat.mul_le_mul_left _ card_biUnion_le
    _ = H * t.card * (fib 1).card := by simp only [e,sum_const,smul_eq_mul,mul_assoc]
    _ ≤ C * Fintype.card A * (fib 1).card := Nat.mul_le_mul_right _ b
    _ = C * Fintype.card G := by rw [mul_assoc, hcard]

theorem HasTests.union {s t : Set S} {a b : ℕ} (hs : HasTests s a) (ht : HasTests t b) :
    HasTests (s ∪ t) (a+b) := by
  intro H
  obtain ⟨P,g,i,p,u,hp,hu,bu⟩ := hs H
  obtain ⟨Q,h,j,q,v,hq,hv,bv⟩ := ht H
  let r := p.prod q
  let G := r.range
  letI : Fintype G := Fintype.ofFinite _
  let f := (MonoidHom.fst P Q).comp G.subtype
  let k := (MonoidHom.snd P Q).comp G.subtype
  have fs : Function.Surjective f := by
    intro y
    obtain ⟨x,rfl⟩ := hp y
    exact ⟨r.rangeRestrict x,rfl⟩
  have ks : Function.Surjective k := by
    intro y
    obtain ⟨x,rfl⟩ := hq y
    exact ⟨r.rangeRestrict x,rfl⟩
  obtain ⟨w,hw,bw⟩ := refine_card f fs u bu
  obtain ⟨z,hz,bz⟩ := refine_card k ks v bv
  refine ⟨G,inferInstance,inferInstance,r.rangeRestrict,w ∪ z,r.rangeRestrict_surjective,?_,?_⟩
  · rintro x (hx|hx)
    · exact mem_union_left _ (hw _ (hu x hx))
    · exact mem_union_right _ (hz _ (hv x hx))
  · refine (Nat.mul_le_mul_left _ (card_union_le w z)).trans ?_
    rw [mul_add,add_mul]
    exact Nat.add_le_add bw bz

end
end Dynamics.Joint
