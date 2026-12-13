module

public import J2.Univariate.Orders

/-! # When every root order is divisible by the clock denominator -/

@[expose] public section
noncomputable section
open Polynomial
namespace J2

variable {K : Type*} [Field K] {n m : ℕ} {f h : Polynomial K} {a c : K}

theorem pow_of_orders [IsAlgClosed K] (hf : f ≠ 0)
    (hd : ∀ z : K, n ∣ f.rootMultiplicity z) :
    ∃ a : K, ∃ g : Polynomial K, a ≠ 0 ∧ f = C a*g^n := by
  induction hl : f.natDegree using Nat.strong_induction_on generalizing f with
  | h l ih =>
    by_cases hz : f.natDegree = 0
    · have he := eq_C_of_natDegree_eq_zero hz
      exact ⟨f.coeff 0,1,fun h => hf (he.trans (by rw [h,map_zero])),by rw [one_pow,mul_one]; exact he⟩
    obtain ⟨z,hr⟩ := IsAlgClosed.exists_root f (by simp [degree_eq_natDegree hf,hz])
    obtain ⟨g,he,hg⟩ := order_factor hf z
    have gn : g ≠ 0 := fun h => hg (by rw [h,eval_zero])
    have hn := X_sub_C_ne_zero z
    have ht := congrArg natDegree he
    rw [natDegree_mul (pow_ne_zero _ hn) gn,natDegree_pow,natDegree_X_sub_C,mul_one] at ht
    have hp := (rootMultiplicity_pos hf).mpr hr
    have hdg (w : K) : n ∣ g.rootMultiplicity w := by
      have h₁ := hd w
      rw [he,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hn) gn),order_pow hn] at h₁
      exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (hd z) _)).mpr h₁
    obtain ⟨b,p,hb,hq⟩ := ih _ (by omega) gn hdg rfl
    obtain ⟨k,hk⟩ := hd z
    refine ⟨b,(X-C z)^k*p,hb,?_⟩
    conv_lhs => rw [he,hq,hk,mul_comm n,pow_mul]
    rw [mul_pow,mul_left_comm]

theorem Clock.extract {g : Polynomial K} (e : Clock m n f h c)
    (he : f = C a*g^n) : Clock (m*n) n g h c := by
  have hn : C a*g^n ≠ 0 := he ▸ e.nz
  have hg : g ≠ 0 := fun hz => hn (by rw [hz,zero_pow e.den.ne',mul_zero])
  have heq := e.eqn
  rw [he,derivative_mul,derivative_C,zero_mul,zero_add] at heq
  refine ⟨Nat.mul_pos e.pos e.den,e.den,hg,e.source,?_⟩
  apply mul_left_cancel₀ hn
  rw [Nat.cast_mul]
  linear_combination g*heq - (m:Polynomial K)*h*C a*scaled_derivative_pow g n

theorem Clock.divisible_orders [CharZero K] [IsAlgClosed K] (e : Clock m n f h c)
    (hf : 0 < f.natDegree) (hd : ∀ z : K, n ∣ f.rootMultiplicity z) :
    ∃ z : K, f.rootMultiplicity z = f.natDegree := by
  obtain ⟨b,g,hb,he⟩ := pow_of_orders e.nz hd
  have e' := e.extract he
  have hh : f.natDegree = n*g.natDegree := by rw [he,natDegree_C_mul hb,natDegree_pow]
  have hg : 0 < g.natDegree := (Nat.pos_of_mul_pos_left (hh ▸ hf : 0 < n*g.natDegree))
  obtain ⟨z,hz⟩ := e'.one_root_of_dvd hg (dvd_mul_left _ _)
  refine ⟨z,?_⟩
  rw [hh,he,rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hb) (pow_ne_zero _ e'.nz)),
    rootMultiplicity_C,zero_add,order_pow e'.nz,hz]

end J2
