module

public import J2.Moment.Orders

/-! # Three consecutive moments and their translation-invariant determinant -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.Moment

variable {K : Type*} [Field K] {P Q R Z : Plane K} {m M n N h d e k i l : ℕ}
    {a b c : Polynomial K}

theorem read_three (hp : Box P m M) (hq : Box Q n N) (hz : Box Z d e) (hm : 0 < m)
    (hi : m+d = 3+n) (hj : M+e = h+N) (he : x K^(d+1) ∣ y K^h*Q-P*Z) :
    Mark (turn m M P) (turn n N Q) m (slice (turn d e Z) 2) ∧
    Mark (turn m M P) (y K*turn n N Q) m (slice (turn d e Z) 1) ∧
    Mark (turn m M P) (y K*(y K*turn n N Q)) m (slice (turn d e Z) 0) := by
  have hl := turn_low he (by omega : m+d+1 = d+1+m) hm (M+e)
  have hy : Box (y K^h) 3 h :=
    ⟨((bound_y _ _).pow _).mono (by simp [axis]),(bound_y_pow _ _)⟩
  rw [map_sub,hp.turn_mul hz,hi,hj,hy.turn_mul hq,turn_y,
    show y K^3 = y K*(y K*y K) by ring,mul_assoc,mul_assoc] at hl
  have hu := (turn_bound m M P).right
  obtain ⟨L,hL,hv,ha⟩ := extract hu hm hl
  obtain ⟨T,hT,ht,hb⟩ := extract hu hm hL
  obtain ⟨W,hW,hw,_⟩ := extract hu hm hT
  exact ⟨⟨hu,W,hW,by rw [hw,hb,ha]⟩,⟨hu,T,hT,by rw [ht,ha]⟩,⟨hu,L,hL,hv⟩⟩

theorem Mark.add_mul (h : Mark P Q m a) (t : Mark P R m b) (G : Polynomial K) :
    Mark P (Q+along G*R) m (a+G*b) := by
  obtain ⟨L,hL,h₁⟩ := h.data
  obtain ⟨T,hT,h₂⟩ := t.data
  have he : Q+along G*R-P*(L+along G*T) = (Q-P*L)+along G*(R-P*T) := by ring
  refine ⟨h.height,L+along G*T,?_,?_⟩
  · rw [he]
    exact hL.add (((along_bound _).mul hT).mono (by omega))
  · rw [he,slice_add,slice_along_mul,h₁,h₂]; ring

theorem Mark.third (h : Mark P Q m a) (t : Mark P (y K*Q) m b)
    (u : Mark P (y K*(y K*Q)) m c) (hm : 0 < m) (G : Polynomial K) :
    Mark (move G P) (y K*(y K*move G Q)) m (c+G*b+G*(b+G*a)) := by
  have hh := ((u.shift hm G).add_mul (t.shift hm G) G).add_mul (h.next t hm G) G
  have he : move G (y K*(y K*Q))+along G*move G (y K*Q)+along G*(y K*move G Q) =
      y K*(y K*move G Q) := by simp only [map_mul,move,subst_y,moveY]; ring
  rwa [he] at hh

open Polynomial in
theorem det_dvd {G : Polynomial K} (ha : Polynomial.X^d ∣ a)
    (hb : Polynomial.X^(d+k) ∣ b+G*a)
    (hc : Polynomial.X^(d+k+k) ∣ c+G*b+G*(b+G*a)) :
    Polynomial.X^(d+k+(d+k)) ∣ a*c-b*b := by
  rw [show a*c-b*b = a*(c+G*b+G*(b+G*a))-(b+G*a)*(b+G*a) by ring]
  apply dvd_sub
  · rw [show d+k+(d+k) = d+(d+k+k) by omega,pow_add]
    exact mul_dvd_mul ha hc
  · rw [pow_add]
    exact mul_dvd_mul hb hb

theorem det_coeff (ha : a.natDegree ≤ d) (hb : b.natDegree ≤ d+i) (hc : c.natDegree ≤ d+i+i)
    (ht : Polynomial.X^(d+k+(d+k)) ∣ a*c-b*b) (hi : i < k) :
    a.coeff d*c.coeff (d+i+i) = b.coeff (d+i)*b.coeff (d+i) := by
  have hz := Polynomial.X_pow_dvd_iff.mp ht (d+(d+i+i)) (by omega)
  rw [Polynomial.coeff_sub,Polynomial.coeff_mul_add_eq_of_natDegree_le ha hc,
    show d+(d+i+i)=d+i+(d+i) by omega,
    Polynomial.coeff_mul_add_eq_of_natDegree_le hb hb] at hz
  exact sub_eq_zero.mp hz

end J2.Moment
