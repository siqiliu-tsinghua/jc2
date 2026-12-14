module

public import J2.Pivot.Bounds

/-! # Returning the critical product through the reciprocal coordinate -/

@[expose] public section
noncomputable section
namespace J2.Pivot
open Polynomial

variable {K L : Type*} [Field K] [Field L] {P Q : Plane K} {u : L} {a b i j m n k l : ℕ}

def retreat (a b m : ℕ) (P : Plane K) := reindex (dir b a) m 1 P

theorem inv_factor (hu : u ≠ 0) (he : b*i+a*j+k = m) :
    (u^b)⁻¹^i*(u^a)⁻¹^j = (u^m)⁻¹*u^k := by
  rw [inv_pow,inv_pow,← mul_inv,← pow_mul,← pow_mul,← pow_add,← he,pow_add u (b*i+a*j) k,mul_inv,
    mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hu),mul_one]

theorem retreat_scaled (w : K →+* L) (hu : u ≠ 0) (hp : Bound (dir b a) P m) :
    Scaled (u^a)⁻¹ 0 (u^m)⁻¹ (fiber w (u^b)⁻¹ P) (fiber w u (retreat a b m P)) := by
  rw [Scaled,retreat,P.as_sum,map_sum,map_sum,map_sum,Polynomial.sum_comp,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hn := hp _ hd
  let l := ((m:ℤ)-wt (dir b a) d).toNat
  have he : b*d 0+a*d 1+l = m := by
    unfold l
    rw [wt_dir] at hn ⊢
    rw [mul_comm b (d 0),mul_comm a (d 1)]
    omega
  rw [reindex_monomial,monomial_pair,monomial_pair,idx_left,idx_right]
  simp only [map_mul,map_pow,fiber_C,fiber_x,fiber_y,mul_comp,pow_comp,C_comp,X_comp,
    affine,map_zero,add_zero,mul_pow]
  have hh := congrArg (C : L →+* Polynomial L) (inv_factor hu he)
  rw [map_mul,map_pow,map_pow,map_mul,map_pow] at hh
  unfold l at hh
  linear_combination C (w (P.coeff d))*X^(d 1)*hh

theorem retreat_crit (h : Point K L) (hu : u ≠ 0) (hp : Bound (dir b a) P m)
    (hm : a+i = m) :
    Scaled (u^a)⁻¹ 0 (u^i)⁻¹ (h.crit (u^b)⁻¹ P) (h.crit u (retreat a b m P)) :=
  (retreat_scaled _ hu hp).deriv (inv_ne_zero (pow_ne_zero _ hu))
    (by rw [← mul_inv,← pow_add,hm])

theorem reverse_cross [IsAlgClosed L] (h : Point K L)
    (hp : Bound (dir b a) P m) (hq : Bound (dir b a) Q n)
    (hm : a+i = m) (hn : a+j = n) (hd : (h.line 1 (retreat a b m P)).natDegree = k) :
    h.cross (h.e^b)⁻¹ P Q * h.r^(j*k) =
      h.cross h.e (retreat a b m P) (retreat a b n Q) := by
  rw [Point.line,pow_one] at hd
  rw [Point.cross,(retreat_crit h h.en hp hm).whole (retreat_crit h h.en hq hn) h
    (inv_ne_zero (pow_ne_zero _ h.en)) (inv_ne_zero (pow_ne_zero _ h.en)),
    ← (IsAlgClosed.splits _).natDegree_eq_card_roots,hd,map_inv₀,map_pow,inv_pow,← pow_mul,
    mul_right_comm,inv_mul_cancel₀ (pow_ne_zero _ h.rp.ne'),one_mul,Point.cross]

end J2.Pivot
