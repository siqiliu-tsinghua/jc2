module

public import J2.ThreeEightyFour.AtlasAcross

/-! # A quartic identity in every chart -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open scoped Polynomial
open MvPolynomial Residue Cluster Poles

variable {K : Type*} [Field K] {P Q H U V R G W : Plane K} {f L : K[X]} {a b c J z w v : K} {i j k m n r s : ℕ} {S T N D : Plane K} {d t e l : K} {u A B : ℤ} {g : K[X]}

structure Cut (H P Q S U V D : Plane K) : Prop where
  first : P = S^2+2*(H^9*U)
  second : 2*Q-3*(S*P)+S^3 = 3*(H^18*V)
  fourth : S^4 = 3*P^2+6*(S^2*P)-8*(S*Q)-12*(H^27*D)

theorem Pieces.cut (h : Pieces P Q S U V D z v d) : Cut (x K) P Q S U V D := by
  have hh := h.right
  rw [baseThree] at hh
  have ht : 2*Q-3*(S*P)+S^3 = 3*(x K^18*V) := by
    linear_combination hh - 3*S*h.left
  refine ⟨h.left,ht,?_⟩
  linear_combination -3*(P-S^2+2*(x K^9*U))*h.left + 4*S*ht - 12*x K^18*h.det

theorem Cut.map (h : Cut H P Q S U V D) (F : Plane K →ₐ[K] Plane K) :
    Cut (F H) (F P) (F Q) (F S) (F U) (F V) (F D) := by
  constructor
  · simpa only [map_add,map_mul,map_pow,map_ofNat] using congrArg F h.first
  · simpa only [map_add,map_sub,map_mul,map_pow,map_ofNat] using congrArg F h.second
  · simpa only [map_add,map_sub,map_mul,map_pow,map_ofNat] using congrArg F h.fourth

variable {ω : Weight}

theorem Cut.bound_s (h : Cut H P Q S U V D) (hh : Top ω H u)
    (hp : Bound ω P A) (hq : Bound ω Q B) (hd : Bound ω D 0)
    (l : ℤ) (ha : A ≤ 2*l) (hb : B ≤ 3*l) (hc : 27*u < 4*(l+1)) :
    Bound ω S l := by
  by_cases hn : S = 0
  · rw [hn]; exact bound_zero _ _
  obtain ⟨k,hk⟩ := top_exists ω hn
  apply hk.bound.mono
  by_contra! hl
  have ht : Bound ω (S^4) (4*k-1) := by
    rw [h.fourth,← map_ofNat (C : K →+* Plane K) 3,← map_ofNat (C : K →+* Plane K) 6,
      ← map_ofNat (C : K →+* Plane K) 8,← map_ofNat (C : K →+* Plane K) 12]
    refine ((Bound.add ?_ ?_).sub ?_).sub ?_
    · exact ((hp.pow 2).C_mul _).mono (by omega)
    · exact (((hk.bound.pow 2).mul hp).C_mul _).mono (by omega)
    · exact ((hk.bound.mul hq).C_mul _).mono (by omega)
    · exact (((hh.bound.pow 27).mul hd).C_mul _).mono (by omega)
  have := (hk.pow 4).le ht
  omega

variable [CharZero K]

theorem Cut.bound_u (h : Cut H P Q S U V D) (hh : Top ω H u)
    (hp : Bound ω P A) (hs : Bound ω S B) (ha : A ≤ 2*B) :
    Bound ω U (2*B-9*u) := by
  have ht := (hp.mono ha).sub (hs.pow 2)
  rw [h.first,add_sub_cancel_left,← map_ofNat (C : K →+* Plane K)] at ht
  exact strip_factor (hh.pow 9) (unscale (by norm_num : (2:K) ≠ 0) ht) (by omega)

theorem Cut.bound_v (h : Cut H P Q S U V D) (hh : Top ω H u)
    (hp : Bound ω P A) (hq : Bound ω Q B) {k : ℤ}
    (hs : Bound ω S k) (ha : A ≤ 2*k) (hb : B ≤ 3*k) :
    Bound ω V (3*k-18*u) := by
  have ht : Bound ω (2*Q-3*(S*P)+S^3) (3*k) := by
    rw [← map_ofNat (C : K →+* Plane K) 2,← map_ofNat (C : K →+* Plane K) 3]
    exact (((hq.mono hb).C_mul _).sub (((hs.mul hp).mono (by omega)).C_mul _)).add (hs.pow 3)
  rw [h.second,← map_ofNat (C : K →+* Plane K)] at ht
  exact strip_factor (hh.pow 18) (unscale (by norm_num : (3:K) ≠ 0) ht) (by omega)

end J2.ThreeEightyFour.Atlas
