module

public import J2.Six375.Orbit

/-! # Noncancellation of the two degree-three orbits -/

@[expose] public section
noncomputable section
namespace J2.Six375
open Polynomial Residue Poles
open scoped Classical

open OneThirtyTwo (cluster monic_piece noncancel)
variable {K : Type*} [Field K] [CharZero K] {P Q B W : Plane K} {u v a b J : K}

theorem no_pair [IsAlgClosed K] (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v)
    (he : (u+v)^2 = 6*u*v) (hc : IsCoprime (cluster u) (cluster v))
    (ha : a ≠ 0) (hb : b ≠ 0) (hJ : J ≠ 0)
    (hp : border P = C a*(cluster u*cluster v)^4)
    (hq : border Q = C b*(cluster u*cluster v)^5)
    (hj : localJac 12 15 P Q = MvPolynomial.C J*x K^22)
    (h : Piece Q (P^2) B W 30 128) (hr : entry W 11 29 = 0) : False := by
  have hm (z : K) : (cluster z^5).Monic := (monic_X_pow_sub_C _ (by decide)).pow _
  have hd (z : K) : (cluster z^5).natDegree = 15 := by
    rw [cluster,natDegree_pow,natDegree_X_pow_sub_C]
  have hB : border B = cluster u^5*cluster v^5 := by
    apply monic_piece h (by decide) ((hm u).mul (hm v)) _ hb (by rw [hq,mul_pow])
    rw [natDegree_mul (hm u).ne_zero (hm v).ne_zero,hd,hd]
  obtain ⟨U,V,S,T,h₁,h₂,hu',hv',hs⟩ := h.split (k := 15) (l := 15) (by decide) (by decide)
    (hm u) (hd u) (hm v) (hd v) hB hc.pow (by decide : 11 < 128)
  obtain ⟨j,hj',e₁⟩ := orbit hu huv ha hb hJ hp hq hj h₁ hu'
  rw [mul_comm (cluster u)] at hp hq
  obtain ⟨l,hl,e₂⟩ := orbit hv huv.symm ha hb hJ hp hq hj h₂ hv'
  refine noncancel (b := b) hu hv he ha (J := (81/60)*J) (mul_ne_zero (by norm_num) hJ)
    hj' hl ?_ ?_ (hr.symm.trans hs)
  · linear_combination (81/60)*e₁
  · linear_combination (81/60)*e₂

end J2.Six375
