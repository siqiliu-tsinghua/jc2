module

public import J2.OneNinetySix.Reverse

/-! # The exact right hand side in the reversed chart -/

@[expose] public section
noncomputable section
namespace J2.OneNinetySix
open MvPolynomial OneForty Cover

variable {K : Type*} [Field K] {P Q : Plane K} {a t b c d J D E : K}

structure Table (P Q : Plane K) (c d t D E J : K) : Prop where
  left : Shape P 4 c d
  right : Shape Q 7 c d
  source : localJac 4 7 P Q = C J*(drift t c d^2+C D*x K^8+C E*x K^9)

structure Actual (P Q : Plane K) (c d t D E J : K) : Prop extends Table P Q c d t D E J where
  jn : J ≠ 0
  en : E ≠ 0

theorem Input.flip_source [CharZero K] (h : Input P Q a t b c d J) :
    localJac 4 7 (flip 4 4 (result a t b 4 P)) (flip 4 7 (result a t b 7 Q)) =
      C (-J/(2:ℕ)) * (x K^9 + C (β a b)*x K^8 + C (a^2)⁻¹*y K^2) := by
  have he := reindex_mixed (h.left.region h.an (by decide)).bound
    (h.right.region h.an (by decide)).bound
  let j := -J/(2:ℕ)
  have hm : -((-1:ℤ):Plane K)*y K*jac (result a t b 4 P) (result a t b 7 Q) =
      monomial (idx 0 2) j + monomial (idx 0 1) (j*β a b) +
      monomial (idx 2 1) (j*(a^2)⁻¹) := by
    rw [h.source,monomial_pair,monomial_pair,monomial_pair]
    simp only [j,offset,idx_left,idx_right,map_mul,Int.cast_neg,Int.cast_one]
    ring
  rw [hm,map_add,map_add,reindex_term,reindex_term,reindex_term] at he
  refine he.trans ?_
  simp only [wt_mixed,idx_left,idx_right]
  change C j*(x K^9*y K^0)+C (j*β a b)*(x K^8*y K^0)+C (j*(a^2)⁻¹)*(x K^0*y K^2) = _
  rw [map_mul,map_mul,pow_zero,pow_zero]
  unfold j
  ring

theorem Input.actual [CharZero K] (h : Input P Q a t b c d J) :
    ∃ (F G : Plane K) (u v w D E j : K), Actual F G u v w D E j := by
  obtain ⟨r,U,V,L,hv⟩ := Sixfold.Last.prepare a t b c d 2
  let k := Sixfold.Last.tail a t b c d
  let A := a^2
  have hn : A ≠ 0 := pow_ne_zero _ h.an
  refine ⟨_,_,c,k,t,β a b*A,A,(-J/(2:ℕ))*A⁻¹,
    ⟨h.left.shape h.an (by decide) hv,h.right.shape h.an (by decide) hv,?_⟩,
    by simp [h.jn,hn],hn⟩
  have hD : pderiv 1 (drift t c k) = 1 := by simp [drift,x,y]
  rw [moved,moved,localJac_subst_y,hD,mul_one,h.flip_source]
  simp only [map_mul,map_add,map_pow,subst_x,subst_y,subst_C]
  have hc : C A⁻¹*C A = (1:Plane K) := by rw [← map_mul,inv_mul_cancel₀ hn,map_one]
  change C (-J/(2:ℕ))*(x K^9+C (β a b)*x K^8+C A⁻¹*drift t c k^2) = _
  linear_combination -(C (-J/(2:ℕ))*(x K^9+C (β a b)*x K^8))*hc

theorem Table.angular (g : Table P Q c d t D E J) :
    4 * border P * (Polynomial.derivative (border Q)) -
      Polynomial.derivative (border P) * (7*border Q) = Polynomial.C J*Polynomial.X^2 := by
  have he := congrArg border g.source
  rw [border_localJac] at he
  simpa [drift] using he

end J2.OneNinetySix
