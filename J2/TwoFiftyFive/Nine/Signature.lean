module

public import J2.TwoFiftyFive.Nine.Powers

/-! # The three first derivative constraints at the heavy orbit -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyFive.Nine
open Polynomial Residue

variable {K : Type*} [Field K] {B a b c d a' b' c' d' : K}
open Moment (hankel skew)

def dHankel (a b c a' b' c' : K) := a'*c+a*c'-2*b*b'
def dSkew (a b c d a' b' c' d' : K) :=
  2*a*a'*d+a^2*d'-3*(a'*b*c+a*b'*c+a*b*c')+6*b^2*b'

structure Signature (B a b c d a' b' c' d' : K) : Prop where
  first : B*a' = 3*a
  second : B*dHankel a b c a' b' c' = 6*hankel a b c
  third : B*dSkew a b c d a' b' c' d' = 9*skew a b c d

theorem derivative_power {p : Polynomial K} {n : ℕ} (hn : 0 < n)
    (he : p = C (p.coeff n)*X^n) (B : K) :
    B*(derivative p).eval B = n*p.eval B := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [he,derivative_C_mul,derivative_pow,derivative_X,Nat.succ_sub_one]
  simp only [eval_mul,eval_C,eval_X,eval_pow,eval_one,pow_succ]
  ring

theorem Powers.signature {p b c d : Polynomial K} (h : Powers p b c d) (B : K) :
    Signature B (p.eval B) (b.eval B) (c.eval B) (d.eval B)
      ((derivative p).eval B) ((derivative b).eval B)
      ((derivative c).eval B) ((derivative d).eval B) := by
  have h₀ := derivative_power (by decide) h.first B
  have h₁ := derivative_power (by decide) h.second B
  have h₂ := derivative_power (by decide) h.third B
  norm_num [hankel,skew,derivative_mul] at h₀ h₁ h₂
  refine ⟨h₀,?_,?_⟩
  · unfold dHankel hankel
    linear_combination h₁
  unfold dSkew skew
  linear_combination h₂

def read (W : Plane K) (i r : ℕ) := entry W i (18-2*i+r)

theorem read_pair {W : Plane K} {p : Polynomial K} {i : ℕ}
    (he : coeffX W i = (X-C B)^(18-2*i)*p) :
    read (center B W) i 0 = p.eval B ∧ read (center B W) i 1 = (derivative p).eval B := by
  have hh : ∀ r, read (center B W) i r = (p.comp (X+C B)).coeff r := by
    intro r
    rw [read,← coeffX_coeff,coeffX_center,he,mul_comp,pow_comp,sub_comp,X_comp,C_comp,
      add_sub_cancel_right,mul_comm,Nat.add_comm _ r,coeff_mul_X_pow]
  rw [hh,hh]
  constructor
  · simp [coeff_zero_eq_eval_zero]
  have hd := congrArg (eval 0) (derivative_comp p (X+C B))
  rw [← coeff_zero_eq_eval_zero,coeff_derivative] at hd
  simpa using hd

variable {P Q R T U W : Plane K} {f g D : Polynomial K} {J : K}
open TwoTen.Ten (cross)

theorem Sheet.signature [CharZero K] [IsAlgClosed K] (h : Sheet P Q R f g a J)
    (ht : ExchangeData 2 P T a D) (hu : ExchangeData 3 Q U a D)
    (hw : x K^10 ∣ Nine.pole (a^2)^9*cross 15 U-cross 10 T*W)
    (hj : localJac 4 6 T U = MvPolynomial.C (J/2)*x K^9*vertical D)
    (hz : Moment.Box W 9 21) :
    let r := read (center (a^2) W)
    r 6 0 ≠ 0 → Signature (a^2) (r 6 0) (r 7 0) (r 8 0) (r 9 0)
      (r 6 1) (r 7 1) (r 8 1) (r 9 1) := by
  obtain ⟨p,b,c,d,hp,hb,hc,hd,hs⟩ := h.powers ht hu hw hj hz
  have ha := read_pair (i := 6) (B := a^2) (p := p) hp
  have he := read_pair (i := 7) (B := a^2) (p := b) hb
  have hf := read_pair (i := 8) (B := a^2) (p := c) hc
  have hg := read_pair (W := W) (i := 9) (B := a^2) (p := d)
    (by rw [hd]; norm_num)
  dsimp only
  rw [ha.1,he.1,hf.1,hg.1,ha.2,he.2,hf.2,hg.2]
  exact fun hn => (hs hn).signature (a^2)

end J2.TwoFiftyFive.Nine
