module

public import J2.ThreeEightyNine.Quartic.Reduction

/-! # A line through the four weighted values of a cancelling signal -/

@[expose] public section
namespace J2.ThreeEightyNine.Quartic
open ClockReduction

variable {K : Type*} [Field K]

open scoped Classical

theorem interpolate {t : Finset K} (ht : t.card = 4) {f : K → K}
    (hn : ∀ i ∈ t, f i ≠ 0) (h₀ : ∑ i ∈ t, f i = 0) (h₁ : ∑ i ∈ t, i*f i = 0) :
    ∃ a b : K, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ i ∈ t, gap t id i * f i = a*i+b := by
  obtain ⟨p,q,r,s,hpq,hpr,hps,hqr,hqs,hrs,rfl⟩ := Finset.card_eq_four.mp ht
  simp [hpq,hpr,hps,hqr,hqs,hrs] at h₀ h₁
  let a := (p-r)*(p-s)*f p + (q-r)*(q-s)*f q
  let b := -(q*(p-r)*(p-s)*f p + p*(q-r)*(q-s)*f q)
  have he : (p-q)*(p-r)*(p-s)*f p = a*p+b := by unfold a b; ring
  refine ⟨a,b,?_,?_⟩
  · by_contra! h
    rw [h.1,h.2,zero_mul,zero_add] at he
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hpq) (sub_ne_zero.mpr hpr))
      (sub_ne_zero.mpr hps)) (hn p (by simp)) he
  intro i hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi <;> subst i <;> unfold a b gap
  · simp [hpq,hpr,hps,hqr,hqs,hrs]
    ring
  · rw [Finset.erase_insert_of_ne hpq]
    simp [hpr,hps,hqr,hqs,hrs]
    ring
  · rw [Finset.erase_insert_of_ne hpr,Finset.erase_insert_of_ne hqr]
    simp [hpq,hps,hqs,hrs]
    linear_combination (r-p)*(r-q)*(h₁-s*h₀)
  rw [Finset.erase_insert_of_ne hps,Finset.erase_insert_of_ne hqs,Finset.erase_insert_of_ne hrs]
  simp [hpq,hpr,hqr]
  linear_combination (s-p)*(s-q)*(h₁-r*h₀)

theorem two_of_quad {t : Finset K} (ht : t.Nonempty) {f : K → K} {u v : K}
    (h : ∀ i ∈ t, f i ^ 2 = u*f i + v) : TwoValues t f := by
  obtain ⟨i,hi⟩ := ht
  by_cases he : ∀ j ∈ t, f j = f i
  · exact ⟨i,hi,i,hi,fun r hr => Or.inl (he r hr)⟩
  push Not at he
  obtain ⟨j,hj,hij⟩ := he
  have hu : f j + f i - u = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hij)
    linear_combination h j hj - h i hi
  refine ⟨i,hi,j,hj,fun r hr => ?_⟩
  rw [← sub_eq_zero (a:=f r) (b:=f i),← sub_eq_zero (a:=f r) (b:=f j),← mul_eq_zero]
  linear_combination h r hr - h i hi - (f r - f i)*hu

end J2.ThreeEightyNine.Quartic
