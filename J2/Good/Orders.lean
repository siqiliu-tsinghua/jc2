module

public import J2.Good.Dilation

/-! # Logarithmic derivative identities in finite characteristic -/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.Good

variable {K : Type*} [Field K] {f g : Polynomial K} {z : K}

theorem orders (p a b : ℕ) [CharP K p] (hf : f ≠ 0) (hg : g ≠ 0)
    (he : (a : Polynomial K)*derivative f*g = b*f*derivative g) (x : K) :
    a*f.rootMultiplicity x % p = b*g.rootMultiplicity x % p := by
  obtain ⟨u,hu,hu'⟩ := order_factor hf x
  obtain ⟨v,hv,hv'⟩ := order_factor hg x
  let m := f.rootMultiplicity x
  let n := g.rootMultiplicity x
  let T := X-C x
  let U := (m:Polynomial K)*u+T*derivative u
  let V := (n:Polynomial K)*v+T*derivative v
  have hU : T*derivative f = T^m*U := at_order_derivative hu
  have hV : T*derivative g = T^n*V := at_order_derivative hv
  change f = T^m * u at hu
  change g = T^n * v at hv
  have h : a*U*v = b*u*V := by
    apply mul_left_cancel₀ (pow_ne_zero (m+n) (X_sub_C_ne_zero x))
    change T^(m+n)*_ = T^(m+n)*_
    rw [pow_add]
    calc
      _ = ↑a*(T*derivative f)*g := by rw [hU,hv]; ring
      _ = ↑b*f*(T*derivative g) := by linear_combination T*he
      _ = _ := by rw [hV,hu]; ring
  have hx := congrArg (eval x) h
  simp only [U,V,T,eval_mul,eval_natCast,eval_add,eval_sub,eval_X,eval_C,
    sub_self,zero_mul,add_zero] at hx
  apply (CharP.natCast_eq_natCast K p).mp
  rw [Nat.cast_mul,Nat.cast_mul]
  apply mul_right_cancel₀ (mul_ne_zero hu' hv')
  change (a:K)*m*_ = b*n*_
  linear_combination hx

theorem ne_zero (h0 : f.coeff 0 = 1) : f ≠ 0 := by
  intro h
  simp [h] at h0

theorem get_root [IsAlgClosed K] (h0 : f.coeff 0 = 1) (hn : f ≠ 1) :
    ∃ z : K, z ≠ 0 ∧ 0 < f.rootMultiplicity z := by
  have hf := ne_zero h0
  have hd : f.natDegree ≠ 0 :=
    fun h => hn (by rw [eq_C_of_natDegree_eq_zero h,h0,map_one])
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root f (by simp [degree_eq_natDegree hf,hd])
  exact ⟨x,by intro h; subst x; simp [IsRoot,← coeff_zero_eq_eval_zero,h0] at hx,(rootMultiplicity_pos hf).mpr hx⟩

def linear (a : K) : Polynomial K := 1+C a*X

theorem single [IsAlgClosed K] (h0 : f.coeff 0 = 1) (hz : z ≠ 0)
    (h : ∀ t : K, z ≠ t → f.rootMultiplicity t = 0) :
    f = linear (-z⁻¹) ^ f.rootMultiplicity z := by
  obtain ⟨u,hu,hu'⟩ := order_factor (ne_zero h0) z
  have hn : u ≠ 0 := fun e => hu' (by simp [e])
  have hc : u.natDegree = 0 := by
    by_contra hd
    obtain ⟨t,ht⟩ := IsAlgClosed.exists_root u (by simp [degree_eq_natDegree hn,hd])
    have hz' : z ≠ t := fun e => hu' (e.symm ▸ ht)
    have hc := h t hz'
    rw [hu,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) hn)] at hc
    have := (rootMultiplicity_pos hn).mpr ht
    omega
  have he := congrArg (eval 0) hu
  rw [eval_mul,eval_pow,eval_sub,eval_X,zero_sub,eval_C,← coeff_zero_eq_eval_zero,← coeff_zero_eq_eval_zero,h0] at he
  have he' : u.coeff 0 = (-z⁻¹)^f.rootMultiplicity z := by
    rw [← inv_neg,inv_pow]
    exact eq_inv_of_mul_eq_one_right he.symm
  have hl : linear (-z⁻¹) = (X-C z)*C (-z⁻¹) := by
    rw [linear,sub_mul,← map_mul,mul_neg,mul_inv_cancel₀ hz,map_neg,map_neg,map_one]
    ring
  rw [hl,mul_pow,← map_pow,← he',← eq_C_of_natDegree_eq_zero hc]
  exact hu

end J2.Good
