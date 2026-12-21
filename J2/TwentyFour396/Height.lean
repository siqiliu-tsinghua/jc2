module

public import J2.TwentyFour396.AtPanel
import J2.Factors

/-! # Exact weights of quotients on the finite axis -/

@[expose] public section
noncomputable section
namespace J2
open MvPolynomial TwoRoots

variable {K : Type*} [Field K] {P Q : Plane K} {f g : RatPlane K}
  {c : K} {w : Weight} {m n : ℤ}

theorem TwoRoots.RatBound.sub (h : RatBound w f m) (k : RatBound w g m) :
    RatBound w (f-g) m := by
  rw [sub_eq_add_neg]
  exact h.add (by simpa using (TwentyFour396.rat_base w (-1:K)).mul k)

namespace TwentyFour396

def RatTop (w : Weight) (f : RatPlane K) (m : ℤ) : Prop :=
  ∃ P Q : Plane K, ∃ b : ℤ, Top w Q b ∧ Top w P (m+b) ∧ f * embed K Q = embed K P

namespace RatTop

theorem poly (hp : Top w P m) : RatTop w (embed K P) m :=
  ⟨P,1,0,top_of_homogeneous (isWeightedHomogeneous_one K w) one_ne_zero,by rwa [add_zero],
    by simp⟩

theorem scalar (w : Weight) (hc : c ≠ 0) : RatTop w (base K c) 0 :=
  poly (top_C w hc)

theorem bound (h : RatTop w f m) : RatBound w f m := by
  obtain ⟨A,B,i,hB,hA,he⟩ := h
  exact ⟨A,B,i,hB,hA.bound,he⟩

theorem ne (h : RatTop w f m) : f ≠ 0 := by
  obtain ⟨A,B,i,hB,hA,he⟩ := h
  intro hf
  exact (map_ne_zero_iff _ (inj K)).mpr hA.nonzero (by rw [← he,hf,zero_mul])

theorem inverse (h : RatTop w f m) : RatBound w f⁻¹ (-m) := by
  have hn := h.ne
  obtain ⟨A,B,i,hB,hA,he⟩ := h
  refine ⟨B,A,m+i,hA,hB.bound.mono (by omega),?_⟩
  rw [← he,inv_mul_cancel_left₀ hn]

theorem mul (h : RatTop w f m) (k : RatTop w g n) : RatTop w (f*g) (m+n) := by
  obtain ⟨A,B,i,hB,hA,he⟩ := h
  obtain ⟨U,V,j,hV,hU,hu⟩ := k
  refine ⟨A*U,B*V,i+j,hB.mul hV,?_,?_⟩
  · rw [add_add_add_comm]; exact hA.mul hU
  rw [map_mul,map_mul,mul_mul_mul_comm,he,hu]

theorem pow (h : RatTop w f m) (d : ℕ) : RatTop w (f^d) (d*m) := by
  obtain ⟨A,B,i,hB,hA,he⟩ := h
  refine ⟨A^d,B^d,d*i,hB.pow _,?_,?_⟩
  · rw [← mul_add]; exact hA.pow _
  rw [map_pow,map_pow,← mul_pow,he]

theorem add (h : RatTop w f m) (k : RatBound w g n) (hn : n < m) :
    RatTop w (f+g) m := by
  obtain ⟨A,B,i,hB,hA,he⟩ := h
  obtain ⟨U,V,j,hV,hU,hu⟩ := k
  refine ⟨A*V+U*B,B*V,i+j,hB.mul hV,?_,?_⟩
  · rw [← add_assoc]; exact t_add (hA.mul hV) (hU.mul hB.bound) (by omega)
  rw [map_mul,map_add,map_mul,map_mul,← he,← hu]
  ring

end RatTop
end TwentyFour396
end J2
