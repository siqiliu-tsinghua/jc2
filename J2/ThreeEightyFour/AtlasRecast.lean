module

public import J2.ThreeEightyFour.AtlasTripleOrbit
import J2.Poles.Reverse

/-! # Two reindexings from the large root to the quotient coordinates -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open scoped Polynomial
open MvPolynomial Residue Cluster Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V R G W : Plane K} {f L : K[X]} {a b c J z w v : K} {i j k m n r s : ℕ}

def recast (m E : ℤ) (P : Plane K) :=
  reindex (dir 4 (-1)) E 0 (reindex (dir 1 1) m 1 P)

omit [CharZero K] [IsAlgClosed K] in
theorem shifted_level {m : ℕ} (hp : Level (dir 1 1) P m) (a c : K) :
    Bound (dir 1 1) (subst (x K) (shiftY 1 c) (center a P)) m := by
  have hx : Bound (dir 1 1) (x K) 1 := bound_x K _
  have hy : Bound (dir 1 1) (y K) 1 := bound_y K _
  have hh := hp.subst hx (hy.add ((bound_C _ a).mono (by decide)))
  rw [dir_one,mul_one] at hh
  exact hh.subst hx (hy.add ((hx.pow 1).C_mul c))

omit [CharZero K] [IsAlgClosed K] in
theorem recast_source (hp : Bound (dir 4 (-1)) P 16)
    (hq : Bound (dir 4 (-1)) Q 24) (hj : jac P Q = C J*x K) :
    localJac 16 24 (reindex (dir 4 (-1)) 16 0 P) (reindex (dir 4 (-1)) 24 0 Q) =
      C J*x K^33*y K := by
  have he : dir 4 (-1) = mixed (-1) (-4) := by
    funext i
    fin_cases i <;> simp
  rw [he] at hp hq ⊢
  rw [reindex_mixed hp hq,hj,show -((-1:ℤ) : Plane K)*y K*(C J*x K) =
    monomial (idx 1 1) J by simp [monomial_pair]; ring,reindex_term]
  norm_num [wt_mixed]
  ring

omit [IsAlgClosed K] in
theorem second_source (hU : Bound (dir 1 1) U 64) (hV : Bound (dir 1 1) V 96)
    (hl : Bound (inward 5 4) U (-240)) (hr : Bound (inward 5 4) V (-360))
    (ht : localJac 64 96 U V = C J*x K^157) :
    localJac 16 24 (recast 64 16 U) (recast 96 24 V) = C J*x K^33*y K := by
  have h₁ := hU.reverse_slope hl
  have h₂ := hV.reverse_slope hr
  norm_num only [mul_one,show (4:ℤ)-5 = -1 by decide,show (4:ℤ)*64+ -240 = 16 by decide,
    show (4:ℤ)*96+ -360 = 24 by decide] at h₁ h₂
  have h₃ := reverse_source hU hV ht (j := 1) (by decide)
  rw [pow_one] at h₃
  exact recast_source h₁ h₂ h₃

omit [IsAlgClosed K] in
theorem recast_pair (h : Remaining P Q f a b J)
    (hp : U = subst (x K) (shiftY 1 c) (center a P))
    (hq : V = subst (x K) (shiftY 1 c) (center a Q))
    (hl : Bound (inward 5 4) U (-240)) (hr : Bound (inward 5 4) V (-360)) :
    localJac 16 24 (recast 64 16 U) (recast 96 24 V) = C J*x K^33*y K := by
  have hU : Bound (dir 1 1) U 64 := by rw [hp]; exact shifted_level h.left.top a c
  have hV : Bound (dir 1 1) V 96 := by rw [hq]; exact shifted_level h.right.top a c
  have ht : localJac 64 96 U V = C J*x K^157 := by
    rw [hp,hq,localJac_subst_y]
    have hy : pderiv 1 (shiftY 1 c) = 1 := by simp [shiftY,x,y]
    have hx : localJac 64 96 (center a P) (center a Q) = C J*x K^157 := h.face.centered a
    rw [hy,hx,map_mul,map_pow,subst_C,subst_x,mul_one]
  exact second_source hU hV hl hr ht

end J2.ThreeEightyFour.Atlas
