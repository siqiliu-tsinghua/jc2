module

public import J2.Cusp.Short

/-! # Two orders of deficit for an ordinary terminal window (§4.28) -/

@[expose] public section
noncomputable section
namespace J2.Cusp
open Polynomial Pivot

variable {K : Type*} [Field K] {P Q : Plane K} {p q f g A B G : K[X]}
  {m n i j k d b w : ℕ} {J z a c : K}

open scoped Classical
variable [CharZero K]

def bracket (p q : K[X]) := 2*p*derivative q-3*q*derivative p

theorem Short.bracket_bound (h : Short p q b) :
    bracket p q ≠ 0 ∧ (bracket p q).natDegree ≤ b-1 := by
  have hd := h.left
  have hb := h.size
  have hq := h.right
  have hp : 0 < p.natDegree := by omega
  have hn : q ≠ 0 := ne_zero_of_natDegree_gt (by omega : 0 < q.natDegree)
  obtain ⟨hr,hl⟩ := h.difference
  have he : q*bracket p q = p*derivative (q^2-p^3)-3*derivative p*(q^2-p^3) := by
    rw [map_sub,derivative_pow,derivative_pow,bracket]
    norm_num [map_ofNat]
    ring
  have hh : bracket p q ≠ 0 := by
    intro hz
    have ht : RowRel 1 3 p (q^2-p^3) := by
      rw [RowRel,Int.cast_one,one_mul,Int.cast_ofNat]
      rw [hz] at he
      linear_combination -he
    obtain ⟨c,hc,hf⟩ := ht.proportional (by decide) (ne_zero_of_natDegree_gt hp) hr hp
    change (q^2-p^3)^1 = C c*p^3 at hf
    rw [pow_one] at hf
    rw [hf,natDegree_C_mul hc,natDegree_pow] at hl
    omega
  refine ⟨hh,?_⟩
  have ht := natDegree_sub_le (p*derivative (q^2-p^3)) (3*derivative p*(q^2-p^3))
  rw [← he,natDegree_mul hn hh] at ht
  have h₁ := natDegree_mul_le (p := p) (q := derivative (q^2-p^3))
  have h₂ := natDegree_mul_le (p := 3*derivative p) (q := q^2-p^3)
  have h₃ := natDegree_mul_le (p := (3:Polynomial K)) (q := derivative p)
  rw [natDegree_derivative] at h₁ h₃
  norm_num at h₃
  omega

theorem Short.common (h : Short p q b) :
    derivative p ≠ 0 ∧ derivative q ≠ 0 ∧ (gcd (derivative p) (derivative q)).natDegree ≤ b-1 := by
  have := h.size
  refine ⟨derivative_ne_zero.mpr (by rw [h.left]; omega),
    derivative_ne_zero.mpr (by rw [h.right]; omega),?_⟩
  obtain ⟨hn,hh⟩ := h.bracket_bound
  exact (natDegree_le_of_dvd (dvd_sub (dvd_mul_of_dvd_right (gcd_dvd_right _ _) _)
    (dvd_mul_of_dvd_right (gcd_dvd_left _ _) _)) hn).trans hh

theorem Short.deficit [IsAlgClosed K] (h : Short p q b)
    (hg : (gcd (derivative p) (derivative q)).natDegree = b-1)
    (hc : Contact (derivative p) (derivative q)) : False := by
  let G := gcd (derivative p) (derivative q)
  obtain ⟨hp,hq,_⟩ := h.common
  obtain ⟨A,hA⟩ := gcd_dvd_left (derivative p) (derivative q)
  obtain ⟨B,hB⟩ := gcd_dvd_right (derivative p) (derivative q)
  have hw := wronskian hp hq hc rfl hA hB
  have he : bracket p q = G*(2*p*B-3*q*A) := by
    unfold G bracket
    linear_combination 2*p*hB-3*q*hA
  obtain ⟨hn,hl⟩ := h.bracket_bound
  rw [he] at hn hl
  rw [natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at hl
  change G.natDegree = b-1 at hg
  have hh := eq_C_of_natDegree_eq_zero (show (2*p*B-3*q*A).natDegree = 0 by omega)
  have hz : (2*p*B-3*q*A).coeff 0 ≠ 0 :=
    fun e => right_ne_zero_of_mul hn (hh.trans (by rw [e,map_zero]))
  obtain ⟨_,_,_,_,hv⟩ := quadratic hA hp h.left h.size hg (eliminate hA hB hh hz hw)
  exact h.not_quadratic hv

theorem terminal [IsAlgClosed K] {L : Type*} [Field L] [IsAlgClosed L] (t : Point K L)
    (h : Short (border P) (border Q) b) (hd : 4 ≤ d)
    (he : jac P Q = MvPolynomial.C J*x K^d) (hj : J ≠ 0) :
    t.AtMost (d*(b-1)-2) (t.total 1 P Q) := by
  obtain ⟨hp,hq,hg⟩ := h.common
  exact cap t hp hq he hj hd hg h.deficit

end J2.Cusp
