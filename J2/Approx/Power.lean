module

public import J2.Approx.Contact
public import J2.Univariate.Euler

/-! # Approximate roots of arbitrary order near a cluster

If S^r agrees with P below X-order q, no side of S can precede
both the first side of P and q/m, where S starts at Y-height m.
The proof differentiates the putative first face and bounds its degree.
-/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2

variable {K : Type*} [Field K] {P S : Plane K} {m r a b q u v : ℕ}

namespace Approx

open Polynomial in
theorem low_power [CharZero K] {g : Polynomial K} {c : K}
    (hr : 1 < r) (hm : 0 < m) (hd : g.natDegree = m)
    (hl : (Polynomial.C c*Polynomial.X^(r*m)-g^r).natDegree < (r-1)*m) :
    g = Polynomial.C (g.coeff m)*Polynomial.X^m := by
  have h₁ : 0 < r := by omega
  have hx : eulerOp (r*m:ℕ) 1 (Polynomial.C c*Polynomial.X^(r*m)) = 0 := by
    ext i
    rw [coeff_eulerOp,coeff_C_mul_X_pow,coeff_zero]
    split
    · subst i; simp
    · simp
  have hg : g^(r-1)*g = g^r := by rw [← pow_succ,Nat.sub_add_cancel h₁]
  have he : eulerOp (r*m:ℕ) 1 (Polynomial.C c*Polynomial.X^(r*m)-g^r) =
      -(Polynomial.C (r:K)*(g^(r-1)*eulerOp m 1 g)) := by
    simp only [eulerOp,map_sub,derivative_pow g,C_eq_natCast] at hx ⊢
    push_cast at hx ⊢
    linear_combination hx+(r:Polynomial K)*m*hg
  have hle : (eulerOp (r*m:ℕ) 1 (Polynomial.C c*Polynomial.X^(r*m)-g^r)).natDegree ≤
      (Polynomial.C c*Polynomial.X^(r*m)-g^r).natDegree := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [coeff_eulerOp,coeff_eq_zero_of_natDegree_lt hi,mul_zero]
  have hn : g ≠ 0 := by intro hh; rw [hh,natDegree_zero] at hd; omega
  apply euler_single _ (by decide : (1:ℤ) ≠ 0) (one_mul (m:ℤ)).symm
  by_contra hh
  rw [he,natDegree_neg,natDegree_C_mul (Nat.cast_ne_zero.mpr h₁.ne'),
    natDegree_mul (pow_ne_zero _ hn) hh,natDegree_pow,hd] at hle
  omega

theorem low_front_pow (h : x K^q ∣ P) (ht : u*m < v*q) (hm : 0 < m) (hr : 1 < r) :
    (col (front P (r*m) u v)).natDegree < (r-1)*m := by
  have hp := Nat.mul_pos (show 0 < r-1 by omega) hm
  apply lt_of_le_of_lt _ (Nat.sub_lt hp (by decide : 0 < 1))
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  by_contra hn
  obtain ⟨d,hd,he⟩ := profile_hit (i := 1) hn
  have hx := Nat.mul_le_mul_left v (x_order_le h (mem_face_iff.mp hd).1)
  have hy := Nat.mul_le_mul_left u (show (r-1)*m ≤ d 1 by omega)
  have hh := inward_term hd
  rw [show r*m = (r-1)*m+m by rw [← Nat.succ_mul,show (r-1).succ = r by omega],mul_add] at hh
  omega

end Approx

theorem Starts.front_degree (h : Starts P m) (ha : 0 < a) (hb : 0 < b) :
    (col (front P m a b)).natDegree = m := by
  have ht := h.front_height ha b
  have hd := profile_top (homogeneous_face _ _ _) (by decide : (1:Fin 2) ≠ 0)
    (by simp [inward,hb.ne']) ht.nonzero
  exact Nat.cast_injective (R := ℤ) (hd.unique ht)

theorem Starts.power_bound [CharZero K] [IsAlgClosed K] (hs : Starts S m)
    (hp : Starts P (r*m)) (hm : 0 < m) (hr : 1 < r)
    (h : Bound (inward a b) P (-((a:ℤ)*↑(r*m:ℕ))))
    (hd : x K^q ∣ P-S^r) (ht : a*m ≤ b*q) (hq : 0 < q) :
    Bound (inward a b) S (-((a:ℤ)*m)) := by
  obtain ⟨u,v,hu,hv,_,hs',hsw⟩ := Residue.slope hs hm hq
  by_cases hi : a*v ≤ b*u
  · exact Residue.weaken hs' hv hi
  have hl : u*b < v*a := by rw [mul_comm u,mul_comm v]; omega
  have ht' : u*m < v*q := by
    apply Nat.lt_of_mul_lt_mul_left (a := b)
    have hh := Nat.mul_lt_mul_of_pos_right hl hm
    rw [mul_comm u,mul_assoc,mul_assoc] at hh
    rw [mul_left_comm b v]
    exact hh.trans_le (Nat.mul_le_mul_left _ ht)
  obtain ⟨α,_,he⟩ := hp.mono_before h hu hl
  have hf := Approx.low_front_pow hd ht' hm hr
  have hx : front S m u v ^ r = front (S^r) (r*m) u v := by
    unfold front
    rw [← hs'.face_pow]
    congr 2
    push_cast
    ring
  rw [front,map_sub] at hf
  change (col (front P (r*m) u v - front (S^r) (r*m) u v)).natDegree < (r-1)*m at hf
  rw [← hx,he,pow_zero,one_mul,map_sub,map_pow,map_mul,col_C,map_pow,col_y] at hf
  have dd := hs.front_degree hu hv
  have hn : (col (front S m u v)).coeff m ≠ 0 := by
    rw [show (col (front S m u v)).coeff m = (col (front S m u v)).leadingCoeff by
      rw [← Polynomial.coeff_natDegree,dd]]
    exact Polynomial.leadingCoeff_ne_zero.mpr (fun hz => by rw [hz,Polynomial.natDegree_zero] at dd; omega)
  exact False.elim ((hsw ht').2.not_mono (i := 0) (j := m)
    (col_pure_mono (homogeneous_face _ _ _) hv hn (Approx.low_power hr hm dd hf)))

end J2
