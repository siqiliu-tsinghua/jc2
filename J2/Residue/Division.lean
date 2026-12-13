module

public import J2.Residue.Lead

/-!
# A residue before making the denominator monic

If A Q = L P + R with A in K[X] and deg_Y R < m, the coefficient at
Y^(-1) of Q/P is the last row of R divided by A times the top row of P.
Comparison with a finite jet at a regular leading coefficient requires
no localization or series field.
-/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.Residue

variable {K : Type*} [Field K] {P Q R B W : Plane K} {m N : ℕ} {d : ℤ}
  {A : Polynomial K}

structure Fraction (P Q : Plane K) (m : ℕ) (A : Polynomial K) (R : Plane K) : Prop where
  low : Low R m
  data : ∃ L, along A * Q = P * L + R

theorem fraction (hp : Bound (axis 1) P m) (hm : 0 < m) (hq : Bound (axis 1) Q d) :
    ∃ (n : ℕ) (R : Plane K), Fraction P Q m (slice P m ^ n) R := by
  induction he : d.toNat using Nat.strong_induction_on generalizing d Q with
  | h n ih =>
    by_cases hd : (m:ℤ) ≤ d
    · let a := slice P m
      let L := along (slice Q d.toNat) * y K^(d-m).toNat
      let S := along a*Q-P*L
      have hl : Bound (axis 1) L (↑(d-m).toNat) := along_term_bound _ _
      have hs : Bound (axis 1) S (↑d.toNat) :=
        (((along_bound a).mul hq).mono (by omega)).sub ((hp.mul hl).mono (by omega))
      have ht := hp.slice_mul hl
      rw [show m+(d-m).toNat = d.toNat by omega] at ht
      have hw : slice S d.toNat = 0 := by
        rw [show S = _ from rfl,slice_sub,slice_along_mul,ht]
        dsimp only [L,a]
        rw [slice_along_term,ite_eq_left rfl,sub_self]
      obtain ⟨k,R,hr,U,hu⟩ := ih _ (by omega) (hs.drop_slice hw) rfl
      refine ⟨k+1,R,hr,U+along (a^k)*L,?_⟩
      rw [pow_succ,map_mul]
      dsimp only [a,S] at *
      linear_combination hu
    · exact ⟨0,Q,hq.mono (by omega),0,by simp⟩

theorem invert_unit (ha : A.eval 0 ≠ 0) (N : ℕ) :
    ∃ U V : Polynomial K, 1-U*A = Polynomial.X^N*V := by
  have hc : IsCoprime ((Polynomial.X-Polynomial.C 0)^N) A := (coprime_linear ha).pow_left
  rw [map_zero,sub_zero] at hc
  obtain ⟨s,t,he⟩ := hc
  exact ⟨t,s,by linear_combination -he⟩

theorem Fraction.jet (h : Fraction P Q m A R) (hp : Bound (axis 1) P m)
    (hm : 0 < m) (ha : (slice P m).eval 0 ≠ 0) (hq : Bound (axis 1) Q d)
    (hN : 0 < N) :
    ∃ B W : Plane K, Piece P Q B W m N ∧ border P = Polynomial.C ((slice P m).eval 0)*border B ∧
      Polynomial.X^N ∣ slice R (m-1) - A*slice P m*slice W (m-1) := by
  let a := slice P m
  obtain ⟨u,v,hu⟩ := invert_unit ha N
  have hu' : 1-along u*along a = x K^N*along v := by
    rw [← map_mul,← map_one along,← map_sub,hu,map_mul,map_pow,along_X]
  let B := along u*P+along (1-u*a)*y K^m
  have hb : MonicY B m := by
    refine ⟨(((along_bound u).mul hp).mono (by omega)).add (along_term_bound _ _),?_⟩
    dsimp only [B]
    rw [slice_add,slice_along_mul,slice_along_term,ite_eq_left rfl]
    unfold a
    ring
  obtain ⟨L,_,hw⟩ := hb.divide hm ((along_bound u).mul hq)
  let W := along u*Q - B*L
  let Z := along v*(P-along a*y K^m)
  let T := along v*Q
  have he : P = B*along a+x K^N*Z := by
    dsimp only [B,Z]
    rw [map_sub,map_one,map_mul]
    linear_combination (P-along a*y K^m)*hu'
  have hg : Q = W*along a+along a*L*B+x K^N*T := by
    dsimp only [W,T]
    linear_combination Q*hu'
  have hc : IsCoprime (border B) (border (along a)) := by
    rw [border_along]
    refine ⟨0, Polynomial.C ((a.eval 0)⁻¹),?_⟩
    rw [zero_mul,zero_add,← map_mul,inv_mul_cancel₀ ha,map_one]
  refine ⟨B,W,⟨hb,hw,along a,along a*L,Z,T,hc,he,hg⟩,?_,?_⟩
  · have ht := congrArg border he
    rw [map_add,map_mul,map_mul,map_pow,border_x,zero_pow hN.ne',zero_mul,add_zero,
      border_along,mul_comm] at ht
    exact ht
  obtain ⟨D,hd⟩ := h.data
  have ht : x K^N ∣ R-along (A*a)*W := by
    apply low_cancel (h.low.sub (((along_bound _).mul hw).mono (by omega))) hb
      (V := 1) (H := D*along a-along A*along a*L)
    · rw [map_one]; exact ⟨0,1,by simp⟩
    refine ⟨along A*T-D*Z,?_⟩
    rw [map_mul]
    linear_combination -hd - D*he + along A*hg
  obtain ⟨U,hU⟩ := ht
  refine ⟨slice U (m-1),?_⟩
  rw [← slice_x_pow_mul,← hU,slice_sub R,slice_along_mul (A*a)]

end J2.Residue
