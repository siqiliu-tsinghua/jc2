module

public import J2.TwoTwentyEight.Transport
public import J2.TwoTwentyEight.Sixteen

/-! # Endpoint values and first derivatives for the two physical rows -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyEight
open Polynomial Residue
open Check (value)

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R H : Plane K}
    {f g : Polynomial K} {J z : K} {M T : Polynomial K} {Z : Plane K} {ε : K} {i k l : ℕ} {D E U V : Polynomial K} {N : Polynomial K} {u w c d : K} {σ : ℕ → K}

structure Point (M D E : Polynomial K) (z ε d p q u w : K) : Prop where
  first : D.eval z = M.eval z*d*p
  second : E.eval z = (M.eval z)^2*d^2*q
  speed : 13*M.eval z*w = 2*(7*ε*M.eval z+(derivative M).eval z)
  tangent : 14*(M.eval z)^2*u =
    (12*ε*M.eval z-11*w*M.eval z+(derivative M).eval z)*D.eval z+
      M.eval z*(derivative D).eval z
  next : (derivative E).eval z = (9*w-10*ε)*E.eval z+12*u*M.eval z*D.eval z

section
omit [IsAlgClosed K]

omit [CharZero K] in
theorem EndPoint.even (e : EndPoint z ε) (j : ℕ) (hj : j%2 = 0) : ε^j = 1 := by
  have he : j = 2*(j/2) := by omega
  rw [he,pow_mul,pow_two,e.sq,one_pow]

omit [CharZero K] in
theorem EndPoint.odd (e : EndPoint z ε) (j : ℕ) (hj : j%2 = 1) : ε^j = ε := by
  rw [show j = (j-1)+1 by omega,pow_succ,e.even _ (by omega),one_mul]

theorem Rows.point (r : Rows P M D E) (e : EndPoint z ε) (hm : Mother f M)
    (hf : border P = f^2)
    (s : Site (center z P) (center z Q) (MvPolynomial.C ε*center z Z) (ε*M.eval z) J)
    (v : Calibrated (center z P) (MvPolynomial.C ε*center z Z) (ε*M.eval z) J d σ)
    (h : Move (line 14 0 (center z P)) (line 21 0 (center z Q))
      (line 14 1 (center z P)) (line 21 1 (center z Q)) u w c) :
    Point M D E z ε d (value σ 71) (value σ 73) u w := by
  have mn : M.eval z ≠ 0 := right_ne_zero_of_mul s.mn
  have h₀ : coeffX P 0 = span K^14*M^2 := by
    rw [coeffX_zero,hf,hm.factor,mul_pow,← pow_mul]
  have h₁ : coeffX P 1 = span K^12*(M*D) := by rw [r.first,mul_assoc]
  have h₂ := r.second
  have hp := v.mother 1 12 rfl
  have hq := v.mother 2 10 rfl
  rw [e.value h₁,e.even _ (by decide),eval_mul,mul_pow,sq ε,e.sq] at hp
  rw [e.value h₂,e.even _ (by decide),mul_pow,sq ε,e.sq] at hq
  have ha := h.read 14
  have hb := h.read 12
  have hc := h.read 10
  have hw (i j k : ℕ) (he : i+14 = 2*k+j) :=
    line_entry (d := 14) (i := i) (j := j) (k := k) s.p he
  rw [hw 1 15 0 rfl,coeff_eq_zero_of_natDegree_lt (by rw [s.degree]; decide),hw 0 14 0 rfl,
    e.next h₀,e.value h₀] at ha
  rw [hw 1 13 1 rfl,hw 0 14 0 rfl,hw 0 12 1 rfl,e.next h₁,e.value h₀,e.value h₁] at hb
  rw [hw 1 11 2 rfl,hw 0 12 1 rfl,hw 0 10 2 rfl,e.next h₂,e.value h₁,e.value h₂] at hc
  simp (disch := decide) only [e.even,e.odd,derivative_pow,derivative_mul,eval_add,
    eval_mul,eval_pow,eval_C] at ha hb hc
  norm_num at ha hb hc
  constructor
  · apply mul_left_cancel₀ mn
    change 1*_ = _*_*value σ 71 at hp
    linear_combination hp
  · change 1*_ = _*_*value σ 73 at hq
    linear_combination hq
  · apply mul_left_cancel₀ mn
    linear_combination -ha
  · linear_combination -hb
  linear_combination hc

end

def momentValue (m ζ d : K) := m*ζ*d
def momentSlope (m ζ ε d u w : K) := m*ζ*((6*ε-7*w)*d-2*u)

structure MomentJet (N : Polynomial K) (z ε m ζ d u w : K) : Prop where
  base : N.eval z = d^4*momentValue m ζ d
  next : 2*(derivative N).eval z = d^4*momentSlope m ζ ε d u w

omit [IsAlgClosed K] in
theorem Cleared.moment_jet (r : Cleared P Q Z) (e : EndPoint z ε)
    (s : Site (center z P) (center z Q) (MvPolynomial.C ε*center z Z) (ε*M.eval z) J)
    (v : Calibrated (center z P) (MvPolynomial.C ε*center z Z) (ε*M.eval z) J d σ)
    (h : Move (line 14 0 (center z P)) (line 21 0 (center z Q))
      (line 14 1 (center z P)) (line 21 1 (center z Q)) u w c)
    (hn : coeffX Z 5 = span K^4*N) :
    MomentJet N z ε (M.eval z) (value σ 257) d u w := by
  have ha := v.quotient 4 6 rfl
  have hb := v.quotient 5 4 rfl
  rw [entry_scale] at ha hb
  change _ = _*value σ 263 at hb
  rw [← v.same,e.value hn,e.even _ (by decide),one_mul] at hb
  have he : ε ≠ 0 := left_ne_zero_of_mul s.mn
  have hx : entry (center z Z) 4 6 = M.eval z*d^4*value σ 257 := by
    apply mul_left_cancel₀ he
    change _ = _*value σ 257 at ha
    linear_combination ha
  have hy : N.eval z = M.eval z*d^5*value σ 257 := by
    apply mul_left_cancel₀ he
    linear_combination hb
  have hg := r.fifth e s h
  rw [hx,e.value hn,e.next hn,e.odd _ (by decide),e.even _ (by decide),hy] at hg
  norm_num only [Nat.cast_ofNat] at hg
  exact ⟨by rw [hy,momentValue]; ring,by unfold momentSlope; linear_combination hg⟩

end J2.TwoTwentyEight
