module

public import J2.Local.Split

/-! # The inner clock and its degree congruence -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2
variable {K : Type*} [Field K] {P Q H : Plane K} {r s D c k a b d e : ℕ}

theorem Cut.layer (u : Cut r s D c k a b d e) {n : ℕ}
    (hp : Starts P (n*k)) (hb : Bound (inward a b) P (-((a:ℤ)*(n*k : ℕ)))) :
    Layer a b (↑(n*D : ℕ)) P (↑(n*d : ℕ)) (col (front P (n*k) a b)) := by
  have he := layer_of_top (hp.top hb) (↑(n*D : ℕ))
  rw [u.external] at he
  exact he

theorem Chart.layer_source (h : Chart P Q r s D c k) (a b : ℕ) :
    ∃ J : K, Layer a b (↑(r*D : ℕ) + ↑(s*D : ℕ))
      (localJac (↑(r*D : ℕ)) (↑(s*D : ℕ)) P Q) (b*(c:ℤ)) (Polynomial.C J) := by
  obtain ⟨J,hn,hj⟩ := h.equation
  rw [hj]
  have ht := (layer_x_pow (K := K) a b ((r+s)*D-c)).C_mul hn
  have he : (b:ℤ)*c - b*(↑(r*D : ℕ) + ↑(s*D : ℕ)) =
      0 - b*(↑((r+s)*D-c : ℕ)) := by
    rw [Nat.cast_sub h.bound,Nat.add_mul,Nat.cast_add]
    ring
  refine ⟨J,?_,?_⟩
  · rw [he]; exact ht.top
  · rw [he,ht.row,mul_one]

section
open Polynomial
variable [CharZero K]

theorem Clock.of_power {f S : Polynomial K} {z α : K}
    (h : Clock e (r*d) (Polynomial.C α * f^r) S z)
    (hr : 0 < r) (hd : 0 < d) (hf : f ≠ 0) (hα : α ≠ 0) :
    Clock e d f S (z/r) := by
  have hr' : (r:K) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  refine ⟨h.pos,hd,hf,div_ne_zero h.source hr',?_⟩
  have hh := h.eqn
  rw [derivative_mul,derivative_C,zero_mul,zero_add,Nat.cast_mul] at hh
  have hz : (r:Polynomial K)*Polynomial.C (z/r) = Polynomial.C z := by
    rw [← map_natCast (Polynomial.C : K →+* Polynomial K),← map_mul,mul_div_cancel₀ z hr']
  have hn := mul_ne_zero (Polynomial.C_ne_zero.mpr hα) (pow_ne_zero r hf)
  apply mul_left_cancel₀ (mul_ne_zero hn (Nat.cast_ne_zero.mpr hr.ne' : (r:Polynomial K) ≠ 0))
  linear_combination f*hh - (e:Polynomial K)*S*Polynomial.C α*scaled_derivative_pow f r -
    Polynomial.C α*f^r*f*hz

theorem Chart.clock (h : Chart P Q r s D c k) (t : Tie P Q r s k a b)
    (u : Cut r s D c k a b d e) (hH : Split P Q H r s k a b) :
    ∃ S : Polynomial K, Clock e d (col H) S (-(b:K)/r) ∧ 1 ≡ S.natDegree [MOD b] := by
  obtain ⟨α,β,hα,_,hP,hQ⟩ := hH.powers
  have hf := u.layer h.first t.first
  have hg := u.layer h.second t.second
  rw [hP,map_mul,map_pow,col_C] at hf
  obtain ⟨J,hj⟩ := h.layer_source a b
  have hrel : RowRel (↑(r*d : ℕ)) (b*(c:ℤ)-a-e) (Polynomial.C α*(col H)^r) (Polynomial.C J) := by
    rw [← u.source_int,sub_self]
    exact rowRel_C _ _ _
  have hdeg : 0 < (Polynomial.C α * (col H)^r).natDegree := by
    rw [natDegree_C_mul hα,natDegree_pow,hH.degree t.bp]
    exact Nat.mul_pos h.rp h.kp
  obtain ⟨S,hclock,hdiv⟩ := local_eliminate hf hg hj (Nat.cast_pos.mpr t.bp)
    (Nat.cast_pos.mpr (Nat.mul_pos h.rp u.dp)) (Nat.cast_pos.mpr u.ep) hdeg hrel
  rw [Int.toNat_natCast,Int.toNat_natCast,Int.cast_natCast] at hclock
  refine ⟨S,hclock.of_power h.rp u.dp (hH.col_ne t.bp) hα,?_⟩
  apply Nat.ModEq.cancel_left_of_coprime t.coprime.symm.gcd_eq_one
  rw [Nat.modEq_iff_dvd,mul_one,Nat.cast_mul]
  rwa [mul_sub,mul_one] at hdiv

end
end J2
