module

public import J2.LightEight.Solution
public import J2.DoubleSeven.Response

/-! # Reading the same angular velocity in the sextic and in the three rows -/

@[expose] public section
noncomputable section
namespace J2.LightEight
open Polynomial Poles DoubleSeven
open Residue hiding line

variable {K : Type*} [Field K] {P Q R W U : Plane K} {F G H E Z f : K[X]}
    {a b c d u v w e τ β α J t : K} {j k i r l : ℕ}
open TwoTwentyEight hiding Twin
variable {n : ℕ}
variable {p q ν μ x y z s h g d₀ d₁ ε : K}
variable {M T A B : K[X]} {m : K}
open Check (value)

private theorem top_read (h : Twin P Q R f J) (hm : Sextic f M) (e : EndPoint z ε) :
    entry (center z P) 0 15 = 14*ε*M.eval z^2+2*M.eval z*(derivative M).eval z := by
  have hg : coeffX P 0 = span K^14*M^2 := by
    rw [coeffX_zero,h.first,hm.factor,mul_pow,← pow_mul]
  have he := e.next hg
  rw [he,eval_pow,derivative_pow]
  rcases e with ⟨_,rfl⟩|⟨_,rfl⟩ <;> norm_num

private theorem velocity [CharZero K] (h : Twin P Q R f J) (hm : Sextic f M) (e : EndPoint z ε)
    (s : Site (center z P) (center z Q) W (ε*M.eval z) J)
    (v : Move (line 14 0 (center z P)) (line 21 0 (center z Q)) (line 14 1 (center z P))
      (line 21 1 (center z Q)) u w c) :
    ε*(derivative M).eval z = (13*(ε*w/2)-7)*M.eval z := by
  have ht := v.read 14
  rw [line_entry s.p (i := 1) (j := 14+1) (k := 0) rfl,top_read h hm e,
    coeff_eq_zero_of_natDegree_lt (by rw [s.degree]; decide),line_entry s.p (k := 0) rfl,
    s.left] at ht
  apply mul_left_cancel₀ (right_ne_zero_of_mul s.mn)
  rcases e with ⟨_,rfl⟩|⟨_,rfl⟩ <;> norm_num only [Nat.cast_ofNat] at ht
  · linear_combination -ht/2
  linear_combination ht/2

structure Motion (F G H M : K[X]) (z ε : K) : Prop where
  flow : ∃ u w a b, Flow F G H ε z u w a b ∧
    ε*(derivative M).eval z = (13*(w/2)-7)*M.eval z

theorem observe [CharZero K] (h : Twin P Q R f J) (hm : Sextic f M) (e : EndPoint z ε)
    (t : Clearing P Q W) (o : Rows W α F G H)
    (s : Site (center z P) (center z Q) (MvPolynomial.C ε*center z W) (ε*M.eval z) J) :
    Motion F G H M z ε := by
  obtain ⟨u,w,c,hv⟩ := s.moves
  have v := site_variation s hv
  have r := t.high e s c
  obtain ⟨V,hw,hr⟩ := v.normal_bound r (line_le s.z 0)
  have g := read_raw (v.tangent_bound r) hr hw (odd_zero s)
  refine ⟨_,_,_,_,g.flow e o.nz ?_ (Profile.read o.first e s (by decide) rfl c)
    (Profile.read o.second e s (by decide) rfl c) (Profile.read o.third e s (by decide) rfl c),
    velocity h hm e s hv⟩
  rw [line_entry (d := 14) s.z (k := 4) (by decide),entry_scale,Profile.value o.base (by decide) e,
    e.six,one_mul,eval_C]

end J2.LightEight
