module

public import J2.TwoForty.Triple.Read
public import J2.Quintic.Shift

/-! # Degree bounds and principal parts in the six retained rows -/

@[expose] public section
noncomputable section
namespace J2.TwoForty.First
open MvPolynomial Residue

variable {K : Type*} [Field K] {E F L U V R S : Plane K} {J c d e s a b : K}
    {i : ℕ}

/-- Only a constant and a fourth row can occur in the reduced weight
before the sixth row. -/
structure Flat (L : Plane K) : Prop where
  one : coeffX L 1 = 0
  two : coeffX L 2 = 0
  three : coeffX L 3 = 0
  five : coeffX L 5 = 0

theorem Flat.sq (h : Flat L) : Flat (L^2) := by
  constructor <;> norm_num [pow_two,coeffX_mul,Finset.sum_range_succ,h.one,h.two,h.three,h.five]

theorem no_linear (hl : x K^6 ∣ L-(C (1:K)*y K+C s*(x K^4*y K)))
    (V : Plane K) (c : K) (hi : i < 6) :
    (coeffX (L^2*V+C c) i).coeff 1 = 0 := by
  let M := 1+C s*x K^4
  have hm : x K^6 ∣ L-y K*M := by
    convert hl using 1
    simp [M];ring
  have ht : x K^6 ∣ L^2*V+C c-(vertical (Polynomial.X^2)*(M^2*V)+vertical (Polynomial.C c)) := by
    rw [vertical_C,map_pow,vertical_X,show L^2*V+C c-(y K^2*(M^2*V)+C c) =
      (L-y K*M)*((L+y K*M)*V) by ring]
    exact dvd_mul_of_dvd_left hm _
  rw [coeffX_eq ht hi,coeffX_add,coeffX_vertical_mul,coeffX_vertical,Polynomial.coeff_add,
    Polynomial.coeff_X_pow_mul',ite_eq_right (by decide : ¬ 2 ≤ 1)]
  split <;> simp

structure Data (E F L R S : Plane K) (J a b : K) : Prop where
  phys : Physical E F 1 J
  laws : Laws a b
  left : border E = leadE a b
  right : border F = leadF a b
  weight : border L = Polynomial.X
  flat : Flat L
  first : Bound (slope 7) (L*F-E*R) 51
  second : Bound (slope 7) (L^2*F^2-E^2*S) 126
  topR : border R = part1 a
  topS : border S = part2 a b
  one : (coeffX R 1).coeff 1 = 0
  five : (coeffX R 5).coeff 1 = 0
  zero1 : (coeffX S 1).coeff 0 = 0
  zero3 : (coeffX S 3).coeff 0 = 0
  last : coeffX S 1 = 0 → (coeffX S 5).coeff 1 = 0

theorem Origin.data_at [CharZero K] (h : Origin E F L U V 1 J c d e 1 s) :
    ∃ R S a b, Data E F L R S J a b := by
  obtain ⟨a,b,hg,hE,hF⟩ := h.data.angle
  have hh (i : ℕ) (hi : i < 6) :
      coeffX L i = (if i = 0 then Polynomial.X else 0) +
        (if i = 4 then Polynomial.C s*Polynomial.X else 0) := by
    rw [coeffX_eq h.approx hi,show C (1:K)*y K = vertical Polynomial.X by simp,
      show C s*(x K^4*y K) = x K^4*vertical (Polynomial.C s*Polynomial.X) by simp;ring,
      coeffX_add,coeffX_vertical,coeffX_x_vertical]
  have hl : border L = Polynomial.X := by simpa using hh 0 (by decide)
  have flat : Flat L := ⟨by simpa using hh 1 (by decide),by simpa using hh 2 (by decide),
    by simpa using hh 3 (by decide),by simpa using hh 5 (by decide)⟩
  let R := L^2*U+C c
  let S := L^2*V+C d*x K*L+C e
  have h₁ : Bound (slope 7) (L*F-E*R) 51 := h.rel.first
  have h₂ : Bound (slope 7) (L^2*F^2-E^2*S) 126 := h.rel.second
  have hz1 : (coeffX S 1).coeff 0 = 0 := by
    norm_num [S,coeffX_add,coeffX_mul,Finset.sum_range_succ,flat.sq.one,hl]
    rw [← vertical_C,coeffX_vertical];simp
  have hz3 : (coeffX S 3).coeff 0 = 0 := by
    have ht : coeffX (C d*x K*L) 3 = 0 := by
      rw [show C d*x K*L = x K^1*(C d*L) by ring,show 3 = 1+2 by rfl,coeffX_pad,
        ← vertical_C,coeffX_vertical_mul,flat.two,mul_zero]
    norm_num [S,coeffX_add,ht,coeffX_mul,Finset.sum_range_succ,flat.sq.one,flat.sq.two,flat.sq.three,hl]
    rw [← vertical_C,coeffX_vertical];simp
  refine ⟨R,S,a,b,h.data,hg,hE,hF,hl,flat,h₁,h₂,?_,?_,
    no_linear h.approx U c (by decide),no_linear h.approx U c (by decide),hz1,hz3,?_⟩
  · have hr := h₁.coeffX_le (by decide) (i := 0) (j := 7) (by decide)
    rw [coeffX_zero,map_sub,map_mul,map_mul,hl,hE,hF] at hr
    exact first_part hr
  · have hs := h₂.coeffX_le (by decide) (i := 0) (j := 18) (by decide)
    have hz : (coeffX (L^2*F^2-E^2*S) 0).coeff 18 = 0 := by
      simp only [S,coeffX_zero,map_sub,map_mul,map_pow,map_add,border_x,mul_zero,zero_mul,add_zero,
        border_C]
      exact h.sharp
    have hn : (coeffX (L^2*F^2-E^2*S) 0).natDegree ≤ 17 := by
      apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      intro i hi
      rcases (show 18 ≤ i from hi).eq_or_lt with rfl|hi
      · exact hz
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (hs.trans_lt hi)
    rw [coeffX_zero,map_sub,map_mul,map_pow,map_pow,map_mul,map_pow,hl,hE,hF] at hn
    exact second_part hn
  intro hs
  have hd : d = 0 := by
    have ht := congrArg (fun T : Polynomial K => T.coeff 1) hs
    rw [show S = (L^2*V+C e)+x K^1*(C d*L) by unfold S;ring,coeffX_add,Polynomial.coeff_add,
      no_linear h.approx V e (by decide),← show 1+0 = (1:ℕ) from rfl,coeffX_pad,coeffX_zero,
      map_mul,border_C,hl] at ht
    simpa using ht
  simpa [S,hd] using no_linear h.approx V e (by decide : 5 < 6)

end J2.TwoForty.First
