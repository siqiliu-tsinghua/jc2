module

public import J2.TwoForty.Triple.Interpolate

/-! # The centered cubic at depth eight thirds -/

@[expose] public section
noncomputable section
namespace J2.TwoForty.First
open MvPolynomial Residue

variable {K : Type*} [Field K] {a c d e l z α : K}

set_option maxHeartbeats 800000 in
theorem expansion_eight
    (h₁ : (3*a^2-a^2)*z+c*a^2+d = 0)
    (h₂ : (3*a^2-a^2)*α+a*(3*z^2+2*c*z+e) = 0) (l : K) :
    ∃ H, zoom 8 3 (Residue.slide z α (center a (cubic a c d e l))) =
      x K^8*(C (3*a^2-a^2)*y K+x K*H) := by
  let T := C α+x K^2*y K
  let S := C z+x K^3*T
  refine ⟨S^3+C c*S^2+C e*S+C l+C a*T*(3*(S+C z)+2*C c),?_⟩
  have h₃ := congrArg (C (σ := Fin 2)) h₁
  have h₄ := congrArg (C (σ := Fin 2)) h₂
  simp only [map_sub,map_mul,map_pow,map_add,map_zero,map_ofNat] at h₃ h₄
  dsimp only [S,T]
  simp only [center,cubic,Residue.slide,zoom,map_add,map_mul,map_pow,subst_x,subst_y,subst_C,
    map_neg,map_ofNat,map_sub]
  linear_combination x K^3*h₃+x K^6*h₄

theorem weight_eight [CharZero K] (ha : a ≠ 0) (o b z α : K) :
    ∃ G L, Test G a ∧ Fits G o 0 b ∧
      zoom 8 3 (Residue.slide z α (center a G)) = x K^8*L ∧ (border L).natDegree = 1 := by
  obtain ⟨c,d,e,l,ht,h₀,hn,h₁,h₂⟩ := parameters ha o b z α
  obtain ⟨H,hH⟩ := expansion_eight h₁ h₂ l
  refine ⟨_,_,ht,h₀,hH,?_⟩
  rw [map_add,map_mul,map_mul,border_x,zero_mul,add_zero,border_C,border_y,
    Polynomial.natDegree_C_mul hn,Polynomial.natDegree_X]

end J2.TwoForty.First
