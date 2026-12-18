module

public import J2.GD.Triples.Law

/-! # The clock at two orbits of four triple roots -/

@[expose] public section
noncomputable section
namespace J2.TwentyEight352
open Polynomial Residue Poles GD GD.Triples
open scoped Classical

variable {K : Type*} [Field K] {P Q H U V R : Plane K}
    {a b u v z t J l x₁ x₂ : K} {f L S : K[X]}
variable {p q d e : K}

def clusters (a b : K) : K[X] := (X^4-C a)*(X^4-C b)

def quartic (p q : K) : K[X] := X^8-C p*X^4+C q

theorem pair_eq (a b : K) : clusters a b = quartic (a+b) (a*b) := by
  simp only [clusters,quartic,map_add,map_mul]
  ring

theorem unfold_clock (h : Relation (quartic p q) (X^4-C u) L l) :
    36*(X^11*L)-C (40*u+16*p)*(X^7*L)+C (20*p*u-4*q)*(X^3*L) -
    4*(X^12*derivative L-C (p+u)*(X^8*derivative L)+
    C (q+p*u)*(X^4*derivative L)-C (q*u)*derivative L) = C l := by
  unfold Relation quartic at h
  simp only [derivative_add,derivative_sub,derivative_C_mul,derivative_pow,derivative_C] at h
  simp only [map_add,map_sub,map_mul,map_ofNat]
  norm_num [map_ofNat] at h
  linear_combination h

structure Rows (p q u d e : K) : Prop where
  first : 4*d + 5*p - u = 0
  second : d*p - 5*d*u + 8*e - 4*p*u - 10*q = 0
  third : -6*d*q - 3*e*p - 9*e*u + 9*q*u = 0
  fourth : 5*d*q*u + 4*e*p*u - 2*e*q = 0

variable [CharZero K]

set_option maxHeartbeats 850000 in
theorem read_clock (h : Relation (quartic p q) (X^4-C u) L l)
    (hm : L.Monic) (hd : L.natDegree = 9) :
    Rows p q u (L.coeff 5) (L.coeff 1) := by
  have hh := unfold_clock h
  have ht : L.coeff 9 = 1 := by rw [← hd,coeff_natDegree,hm.leadingCoeff]
  have hz (n) (hn : 9 < n) : L.coeff n = 0 :=
    coeff_eq_zero_of_natDegree_lt (hd.trans_lt hn)
  have h₁ := congrArg (fun r => coeff r 16) hh
  have h₂ := congrArg (fun r => coeff r 12) hh
  have h₃ := congrArg (fun r => coeff r 8) hh
  have h₄ := congrArg (fun r => coeff r 4) hh
  simp only [coeff_sub,coeff_add,coeff_ofNat_mul,coeff_C_mul,coeff_X_pow_mul',coeff_derivative,
    coeff_C] at h₁ h₂ h₃ h₄
  norm_num [ht,hz 13 (by decide),hz 17 (by decide)] at h₁ h₂ h₃ h₄
  exact ⟨by linear_combination h₁/4,by linear_combination h₂/4,
    by linear_combination h₃/4,by linear_combination h₄/4⟩

/-- The two lower rows fix the first two symmetric functions of
a(a-u) and b(b-u). There is no choice of order on the two orbits. -/
theorem Rows.solve (h : Rows p q u d e) (hq : q ≠ 0) :
    p^2-2*p*u+9*u^2 = 0 ∧ 2*q = p*u-3*u^2 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  have hd : d = (u-5*p)/4 := by linear_combination h₁/4
  subst d
  have he : e = 5*((p-u)^2+8*q)/32 := by linear_combination h₂/8
  subst e
  have ha : (p-u)*(p^2+2*p*u-8*q-3*u^2) = 0 := by linear_combination -32*h₃/15
  have hb : 2*p^3*u-p^2*q-4*p^2*u^2-2*p*q*u+2*p*u^3-8*q^2+3*q*u^2 = 0 := by
    linear_combination 16*h₄/5
  have hp : p-u ≠ 0 := by
    intro hn
    have := sub_eq_zero.mp hn
    subst p
    exact pow_ne_zero 2 hq (by linear_combination -hb/8)
  have hc := (mul_eq_zero.mp ha).resolve_left hp
  have h₅ : p^2-2*p*u+9*u^2 = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hp)
    linear_combination (p^2+2*p*u+4*q-3*u^2)*hc - 4*hb
  exact ⟨h₅,by linear_combination (h₅-hc)/4⟩

theorem Rows.values (h : Rows (a+b) (a*b) u d e) (ha : a ≠ 0) (hb : b ≠ 0) :
    a*(a-u)+b*(b-u) = -6*u^2 ∧ a*(a-u)*(b*(b-u)) = 3*u^4 := by
  obtain ⟨h₁,h₂⟩ := h.solve (mul_ne_zero ha hb)
  constructor
  · linear_combination h₁ - h₂
  have h₃ : (a*b)*(a*b-(a+b)*u+u^2) = 3*u^4 := by
    linear_combination ((a*b)/2 - ((a+b)*u+u^2)/4)*h₂ - u^2*h₁/4
  linear_combination h₃

end J2.TwentyEight352
