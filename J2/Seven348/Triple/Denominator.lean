module

public import J2.Seven348.Triple.Jet
public import J2.DoubleSeven.Coefficients

/-! # The two denominator corrections for three sites -/

@[expose] public section
noncomputable section
namespace J2.Seven348.Triple
open Polynomial Poles
open scoped Classical

open TwoTwentyEight DoubleSeven
open Residue hiding line

variable {K : Type*} [Field K] {P Q Z S : Plane K} {T M L D E G H F U V A B a b : K[X]}
    {c d j e g h z w u m J ε : K} {s : Finset K} {n i k : ℕ}

def rowTwo (g h : K) (F G H : K[X]) : K[X] :=
  4*H-28*C g*X*G+(112*C g^2-28*C h)*X^2*F

theorem windows (hz : z ∈ s) (p : Window z (nodes s) ε g h) :
    let S := MvPolynomial.C (ε^7)⁻¹*center z (Cleared.den s)
    line 7 0 S = X^7 ∧ line 7 1 S = 7*C g*X^8 ∧
    line 7 2 S = (21*C g^2+7*C h)*X^9 := by
  obtain ⟨L,hL,l⟩ := p.expand
  have ht := (Cleared.den_weight hz).C_mul (ε^7)⁻¹
  dsimp only
  rw [Cleared.den,center_vertical,← taylor_apply,taylor_pow,hL,mul_pow,
    ← vertical_C,← map_mul] at ht ⊢
  have hy := l.pow 7
  norm_num [Nat.choose] at hy
  have he := p.unit
  rw [line_monomial (d := 7) ht,line_monomial (d := 7) ht,line_monomial (d := 7) ht,
    coeff_C_mul,coeff_C_mul,coeff_C_mul,show 0+7 = 7+0 from rfl,add_comm 1,add_comm 2,
    coeff_X_pow_mul,coeff_X_pow_mul,coeff_X_pow_mul,hy.left,hy.middle,hy.right,
    inv_mul_cancel₀ (pow_ne_zero _ he),map_one,one_mul]
  rw [mul_left_comm (ε^7)⁻¹ _ (ε^7),mul_left_comm (ε^7)⁻¹ _ (ε^7),
    inv_mul_cancel₀ (pow_ne_zero _ he)]
  norm_num [map_add,map_mul,map_pow,map_ofNat]
  ring

private theorem two_product (P Q : Plane K) :
    coeffX (P*Q) 2 =
      border P*coeffX Q 2+coeffX P 1*coeffX Q 1+coeffX P 2*border Q := by
  simp [coeffX_mul,Finset.sum_range_succ]

theorem high_two (s : Site P Q Z m J) (hs : Bound (inward 1 2) S (-7))
    (hl : line 7 0 S = X^7) (hn : line 7 1 S = 7*C g*X^8) (hd : line 7 2 S = (21*C g^2+7*C h)*X^9)
    (hx : x K^8 ∣ S*Q-P*Z) :
    (line 14 0 P*line 14 2 Z+line 14 1 P*line 14 1 Z+line 14 2 P*line 14 0 Z-
      (X^7*line 21 2 Q+7*C g*X^8*line 21 1 Q+(21*C g^2+7*C h)*X^9*line 21 0 Q)).natDegree ≤ 14 := by
  have hr := line_difference (s.p.mul s.z) (hs.mul s.q) ((dvd_neg.mpr hx).trans
    (by rw [neg_sub])) 2
  have hp : expandAt 28 (P*Z) = expandAt 14 P*expandAt 14 Z := s.p.reindex_mul s.z _
  have hq : expandAt 28 (S*Q) = expandAt 7 S*expandAt 21 Q := hs.reindex_mul s.q _
  simp only [TwoTwentyEight.line,hp,hq,coeffX_zero,two_product] at hr hl hn hd ⊢
  rwa [hl,hn,hd] at hr

theorem remainders (h₀ : (A*F-X^7*B).natDegree ≤ 12)
    (h₁ : (A*G+a*F-(X^7*b+7*C g*X^8*B)).natDegree ≤ 13)
    (h₂ : (A*H+a*G+D*F-(X^7*E+7*C g*X^8*b+(21*C g^2+7*C h)*X^9*B)).natDegree ≤ 14) (c : K) :
    Remainders A B (2*a) (2*b+C c*A) (4*D) (4*E+2*C c*a) F
      (firstRow g c F G) (rowTwo g h F G H) := by
  let r := A*F-X^7*B
  let s := A*G+a*F-(X^7*b+7*C g*X^8*B)
  let t := A*H+a*G+D*F-(X^7*E+7*C g*X^8*b+(21*C g^2+7*C h)*X^9*B)
  have hr : r.natDegree ≤ 12 := h₀
  have hs : s.natDegree ≤ 13 := h₁
  have ht : t.natDegree ≤ 14 := h₂
  refine ⟨h₀,?_,?_⟩
  · rw [show A*firstRow g c F G+2*a*F-X^7*(2*b+C c*A) = 2*s-14*C g*X*r by
      unfold s r firstRow; ring]
    compute_degree; omega
  rw [show A*rowTwo g h F G H+2*a*firstRow g c F G+4*D*F-X^7*(4*E+2*C c*a) =
    4*t-28*C g*X*s+(112*C g^2-28*C h)*X^2*r by
      unfold s r t firstRow rowTwo; ring]
  compute_degree; omega



theorem clear_high (t : Cleared.Clearing P Q Z s n) (hz : z ∈ s)
    (p : Window z (nodes s) ε g h)
    (a : Site (center z P) (center z Q) (MvPolynomial.C (ε^7)⁻¹*center z Z) m J) (c : K) :
    let U := center z P
    let V := center z Q
    let W := MvPolynomial.C (ε^7)⁻¹*center z Z
    Remainders (line 14 0 U) (line 21 0 V) (2*line 14 1 U)
      (2*line 21 1 V+C c*line 14 0 U) (4*line 14 2 U)
      (4*line 21 2 V+2*C c*line 14 1 U) (line 14 0 W)
      (firstRow g c (line 14 0 W) (line 14 1 W))
      (rowTwo g h (line 14 0 W) (line 14 1 W) (line 14 2 W)) := by
  have hd := t.shift z
  rw [map_mul] at hd
  have hv : x K^8 ∣ MvPolynomial.C (ε^7)⁻¹*center z (Cleared.den s)*center z Q-
      center z P*(MvPolynomial.C (ε^7)⁻¹*center z Z) := by
    rw [mul_assoc,mul_left_comm (center z P),← mul_sub]
    exact dvd_mul_of_dvd_right hd _
  obtain ⟨h₀,h₁,h₂⟩ := windows hz p
  have hs := (Cleared.den_weight hz).C_mul (ε^7)⁻¹
  obtain ⟨hA,hB⟩ := a.high hs h₀ h₁ hv
  exact remainders hA hB (high_two a hs h₀ h₁ h₂ hv) c

end J2.Seven348.Triple
