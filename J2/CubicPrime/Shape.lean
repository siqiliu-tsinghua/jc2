module

public import J2.CubicPrime.Factor
public import J2.GD.Jet.Theta
public import J2.GD.Jet.Agree

/-! # Low-degree common factor for the prime orders 23 and 37 -/

@[expose] public section
noncomputable section
namespace J2.CubicPrime
open Polynomial Good

variable {K : Type*} [Field K] {f g l H A B : K[X]} {a b c d : K}
    {p m n w i j u v : ℕ}

local notation "L" => Good.linear

scoped instance prime23 : Fact (Nat.Prime 23) := ⟨by decide⟩
scoped instance prime37 : Fact (Nat.Prime 37) := ⟨by decide⟩

abbrev Small [CharP K 23] := PrimeCorner.Reduction 4 3 23 10 13 17 19 (E := K)
abbrev Large [CharP K 37] := PrimeCorner.Reduction 4 3 37 16 21 27 33 (E := K)

theorem residual_degree (ha : a ≠ 0) (hH : H.coeff 0 = 1)
    (hd : (L a^i*L b^j*H^3).natDegree ≤ m) :
    i + j*(L b).natDegree + 3*H.natDegree ≤ m := by
  rw [natDegree_mul (mul_ne_zero (pow_ne_zero _ (linear_ne _)) (pow_ne_zero _ (linear_ne _)))
    (pow_ne_zero _ (Good.ne_zero hH)),natDegree_mul (pow_ne_zero _ (linear_ne _))
    (pow_ne_zero _ (linear_ne _)),natDegree_pow,natDegree_pow,natDegree_pow,
    degree_linear ha,mul_one] at hd
  exact hd

theorem small [IsAlgClosed K] [CharP K 23] (h : Small f g l) :
    ∃ (a b : K) (H : K[X]), a ≠ b ∧ H.coeff 0 = 1 ∧
      f = L a^8*L b*H^3 ∧ g = L a^3*L b^9*H^4 ∧
      contract 23 (L a^12*L b^13*H^16) = H.map (frobenius K 23) := by
  obtain ⟨a,b,H,hab,hH,hf,hg,hl⟩ := model (u := 8) (v₀ := 1) (r := 3) (s := 9)
    h (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by
      intro i j x y hx hy hxy he
      exact ⟨(i-(8*x+1*y))/3,by omega⟩) (by intros; ring)
  rw [pow_one] at hf
  refine ⟨a,b,H,hab,hH,hf,hg,shrink h hl ?_⟩
  rw [hf,hg]
  ring

theorem large [IsAlgClosed K] [CharP K 37] (h : Large f g l) :
    ∃ (a b : K) (H : K[X]), a ≠ b ∧ H.coeff 0 = 1 ∧
      f = L a^10*L b^2*H^3 ∧ g = L a*L b^15*H^4 ∧
      contract 37 (L a^26*L b^20*H^30) = H.map (frobenius K 37) := by
  obtain ⟨a,b,H,hab,hH,hf,hg,hl⟩ := model (u := 10) (v₀ := 2) (r := 1) (s := 15)
    h (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by
      intro i j x y hx hy hxy he
      exact ⟨(i-(10*x+2*y))/3,by omega⟩) (by intros; ring)
  rw [pow_one] at hg
  refine ⟨a,b,H,hab,hH,hf,hg,shrink h hl ?_⟩
  rw [hf,hg]
  ring

theorem coeff_quotient {U V : K[X]} (hf : f.coeff 0 = 1) (hu : GD.Agree m (U*f) g)
    (ht : GD.Agree m (V*f) g) (hi : i < m) : U.coeff i = V.coeff i := by
  have hh := hu.trans ht.symm
  rw [GD.Agree,← sub_mul,mul_comm,GD.xpow_cancel (by rw [← coeff_zero_eq_eval_zero,hf]; simp)] at hh
  exact GD.Agree.coeff hh hi

theorem frob_mul [Fact (Nat.Prime p)] [CharP K p] (a : K) (g : K[X]) :
    GD.Agree p (L a^p*g) g := by
  rw [GD.Agree,Good.linear,add_pow_char,one_pow,mul_pow,add_mul,one_mul,add_sub_cancel_left]
  exact dvd_mul_of_dvd_left (dvd_mul_left ..) _

end J2.CubicPrime
