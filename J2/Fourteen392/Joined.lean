module

public import J2.Fourteen392.AtRoot

/-! # 统一两个局部首标并将单根坐标换成倒数 -/

@[expose] public section
noncomputable section
namespace J2.Fourteen392
open Polynomial Residue Poles Cluster CommonRow
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V G W R H : Plane K} {f L A B : K[X]} {a b z w J v t : K} {i j k l n m : ℕ}


open ClockReduction
variable {u : Finset K}

open Orbit360
variable {E : Plane K} {F D N S M : K[X]} {c d s r η p e : K}

variable {j₀ j₁ z₀ z₁ h : K} {g k' : ℕ → K}

structure Joined (A S : K[X]) (h η z₀ z₁ j₀ j₁ d t : K) (g k M : ℕ → K) : Prop where
  degree : S.natDegree ≤ 6
  left : AtRoot A S 0 z₀ j₀ t d g
  right : AtRoot (C h⁻¹*A) (C η*S) 1 z₁ j₁ t (h⁻¹^2*η^4*d) k
  scale : η^9*j₀ = h^7*j₁
  moment : ∀ i ≤ 4, η^3*(g (4-i)+t*M i) +
    h*(∑ j ∈ Finset.range (i+1), (i.choose j:K)*k (4-j)) = 0

def mir (u : Finset K) (q : K → K) (i : ℕ) := ∑ z ∈ u, z⁻¹^(4-i)*q z

structure Prepared (u : Finset K) (A S : K[X]) (h η z₀ z₁ j₀ j₁ d : K)
    (g k : ℕ → K) (q : K → K) : Prop extends
    Joined A S h η z₀ z₁ j₀ j₁ d 1 g k (mir u q) where
  normal : A = C ((sites u id).eval 0)⁻¹*sites u id
  ratio : A.eval 1 = h
  ne : h ≠ 0
  unit : η ≠ 0
  simple : ∀ z ∈ u, 12*q z^3*(z*(z-1)^4*eval z (derivative A))^4 = -j₀

omit [CharZero K] [IsAlgClosed K] in
theorem mir_equal (v : K → K) (a : K) (hn : 0 ∉ u) (hi : i ≤ 4) :
    mir u (fun z => a*z^4*v z) i = a*∑ z ∈ u, z^i*v z := by
  rw [mir,Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz => ?_
  have h₁ : z ≠ 0 := fun he => hn (he ▸ hz)
  have h₂ : z⁻¹^(4-i)*z^4 = z^i := by
    have hh : z^4 = z^(4-i)*z^i := by rw [← pow_add,Nat.sub_add_cancel hi]
    rw [hh,inv_pow,← mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ h₁),one_mul]
  linear_combination a*v z*h₂

set_option maxHeartbeats 1500000 in
omit [IsAlgClosed K] in
theorem Duet.prepare {v : K → K} (hx : Duet U V u S J c v) (hn : 0 ∉ u) (hJ : J ≠ 0) :
    ∃ A S' h η z₀ z₁ j₀ j₁ d g k q, Prepared u A S' h η z₀ z₁ j₀ j₁ d g k q := by
  obtain ⟨b,z₀,hb,h₀⟩ := hx.left.read (Or.inl rfl) hJ
  obtain ⟨e,z₁,he,h₁⟩ := hx.right.read (Or.inr rfl) hJ
  let l := (sites u id).eval 0
  let r := (sites u id).eval 1
  have hl : l ≠ 0 := hx.left.unit
  have hr : r ≠ 0 := hx.right.unit
  let h := l⁻¹*r
  let η := e/b
  have he₁ : C h⁻¹*(C l⁻¹*sites u id) = C r⁻¹*sites u id := by
    rw [← mul_assoc,← map_mul,show h⁻¹*l⁻¹ = r⁻¹ by unfold h; field_simp]
  have he₂ : C η*(C b*S) = C e*S := by
    rw [← mul_assoc,← map_mul,div_mul_cancel₀ _ hb]
  have he₃ : h⁻¹^2*η^4*(l⁻¹^2*b^4*c) = r⁻¹^2*e^4*c := by
    unfold h η
    field_simp
  refine ⟨C l⁻¹*sites u id,C b*S,h,η,z₀,z₁,l⁻¹^7*b^9*J,r⁻¹^7*e^9*J,l⁻¹^2*b^4*c,
    fun n => l⁻¹*b^3*entry U n 3,fun n => r⁻¹*e^3*entry V n 3,
    fun z => l⁻¹*b^3*z^4*v z,⟨⟨?_,h₀,?_,?_,?_⟩,rfl,?_,mul_ne_zero (inv_ne_zero hl) hr,
      div_ne_zero he hb,?_⟩⟩
  · exact (natDegree_C_mul_le _ _).trans hx.degree
  · rw [he₁,he₂,he₃]
    exact h₁
  · unfold h η
    field_simp
  · intro i hi
    rw [mir_equal v _ hn hi,one_mul]
    have hh : (∑ j ∈ Finset.range (i+1), (i.choose j:K)*(r⁻¹*e^3*entry V (4-j) 3)) =
        r⁻¹*e^3*∑ j ∈ Finset.range (i+1), (i.choose j:K)*entry V (4-j) 3 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hh,← mul_add,← mul_assoc,← mul_assoc h,
      show η^3*(l⁻¹*b^3) = l⁻¹*e^3 by unfold η; field_simp,
      show h*(r⁻¹*e^3) = l⁻¹*e^3 by unfold h; field_simp]
    linear_combination l⁻¹*e^3*hx.moment i hi
  · rw [eval_mul,eval_C]
  intro z hz
  have hd : eval z (derivative (sites u id)) = gap u id z := sites_derivative id hz
  rw [derivative_C_mul,eval_mul,eval_C,hd]
  linear_combination l⁻¹^7*b^9*hx.simple z hz

end J2.Fourteen392
