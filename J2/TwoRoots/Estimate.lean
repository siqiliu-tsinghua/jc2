module

public import J2.TwoRoots.Eval

/-! # Weight bounds after substitution into the fraction field

A denominator of known top weight converts a rational weight estimate
back into a bound on polynomial support. We use signed weights, so this
also controls orders at the origin.
-/

@[expose] public section
noncomputable section
namespace J2.TwoRoots
open MvPolynomial

variable {K : Type*} [Field K] {w v : Weight} {a b d : ℤ}
  {P Q : Plane K} {f g : RatPlane K}

def RatBound (w : Weight) (f : RatPlane K) (a : ℤ) : Prop :=
  ∃ P Q : Plane K, ∃ b : ℤ, Top w Q b ∧ Bound w P (a+b) ∧ f * embed K Q = embed K P

namespace RatBound

theorem of_poly (h : Bound w P a) : RatBound w (embed K P) a := by
  refine ⟨P,1,0,?_,by rwa [add_zero],by simp⟩
  exact top_of_homogeneous (by simpa using isWeightedHomogeneous_C (σ := Fin 2) w (1 : K))
    one_ne_zero

theorem poly (h : RatBound w (embed K P) a) : Bound w P a := by
  obtain ⟨U,V,b,hV,hU,he⟩ := h
  rw [← map_mul] at he
  rw [← inj K he] at hU
  by_cases hp : P = 0
  · rw [hp]; exact bound_zero _ _
  obtain ⟨d,hd⟩ := top_exists w hp
  exact hd.bound.mono (le_of_add_le_add_right ((hd.mul hV).le hU))

theorem mono (h : RatBound w f a) (ha : a ≤ b) : RatBound w f b := by
  obtain ⟨U,V,c,hV,hU,he⟩ := h
  exact ⟨U,V,c,hV,hU.mono (by omega),he⟩

theorem mul (h : RatBound w f a) (k : RatBound w g b) : RatBound w (f*g) (a+b) := by
  obtain ⟨A,B,i,hB,hA,he⟩ := h
  obtain ⟨U,V,j,hV,hU,hu⟩ := k
  refine ⟨A*U,B*V,i+j,hB.mul hV,(hA.mul hU).mono (by omega),?_⟩
  rw [map_mul,map_mul,mul_mul_mul_comm,he,hu]

theorem add (h : RatBound w f a) (k : RatBound w g a) : RatBound w (f+g) a := by
  obtain ⟨A,B,i,hB,hA,he⟩ := h
  obtain ⟨U,V,j,hV,hU,hu⟩ := k
  refine ⟨A*V+U*B,B*V,i+j,hB.mul hV,((hA.mul hV.bound).mono (by omega)).add
    ((hU.mul hB.bound).mono (by omega)),?_⟩
  rw [map_mul,map_add,map_mul,map_mul,← he,← hu]
  ring

theorem pow (h : RatBound w f a) (n : ℕ) : RatBound w (f^n) (n*a) := by
  obtain ⟨A,B,i,hB,hA,he⟩ := h
  refine ⟨A^n,B^n,n*i,hB.pow _,(hA.pow n).mono (le_of_eq (mul_add ..)),?_⟩
  rw [map_pow,map_pow,← mul_pow,he]

theorem div (h : RatBound w f a) (k : Top w Q b) : RatBound w (f / embed K Q) (a-b) := by
  obtain ⟨A,B,i,hB,hA,he⟩ := h
  refine ⟨A,Q*B,b+i,k.mul hB,hA.mono (by omega),?_⟩
  rw [map_mul,← mul_assoc,div_mul_cancel₀ _ ((map_ne_zero_iff _ (inj K)).mpr k.nonzero),he]

theorem sum {ι : Type*} {s : Finset ι} {u : ι → RatPlane K}
    (h : ∀ i ∈ s, RatBound w (u i) a) : RatBound w (∑ i ∈ s, u i) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using of_poly (bound_zero (K := K) w a)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih (fun j hj => h j (by simp [hj])))

theorem subst (hp : Bound v P d) (hf : RatBound w f (v 0)) (hg : RatBound w g (v 1)) :
    RatBound w (atPair (base K) f g P) d := by
  rw [P.as_sum,map_sum]
  apply sum
  intro m hm
  rw [monomial_pair,map_mul,map_mul,map_pow,map_pow,at_C,at_x,at_y]
  apply ((of_poly (bound_C w (P.coeff m))).mul ((hf.pow _).mul (hg.pow _))).mono
  simpa [wt_pair,mul_comm] using hp m hm

end RatBound
end J2.TwoRoots
