module

public import J2.HeavyRoot

/-!
# A weighted univariate differential equation

The mixed edge and each local splitting give equations of this type.
We keep the scalar on the right general so that signs and changes of
parameter can be read off from the Jacobian identity.
-/

@[expose] public section
noncomputable section
open Polynomial
namespace J2

variable {K : Type*} [Field K] {m n : ℕ} {f h : Polynomial K} {c z : K}

structure Clock (m n : ℕ) (f h : Polynomial K) (c : K) : Prop where
  pos : 0 < m
  den : 0 < n
  nz : f ≠ 0
  source : c ≠ 0
  eqn : (m : Polynomial K)*h*derivative f - (n : Polynomial K)*f*derivative h = C c * f

theorem Clock.nonzero (e : Clock m n f h c) : h ≠ 0 := by
  intro hz
  have he := e.eqn
  rw [hz,map_zero,mul_zero,zero_mul,mul_zero,sub_zero] at he
  exact mul_ne_zero (C_ne_zero.mpr e.source) e.nz he.symm

theorem order_factor (hf : f ≠ 0) (z : K) :
    ∃ g : Polynomial K, f = (X - C z)^f.rootMultiplicity z * g ∧ g.eval z ≠ 0 := by
  obtain ⟨g,he,hn⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd f hf z
  exact ⟨g,he,mt dvd_iff_isRoot.mpr hn⟩

theorem order_le_degree (f : Polynomial K) (z : K) :
    f.rootMultiplicity z ≤ f.natDegree := by
  rw [rootMultiplicity_eq_natTrailingDegree]
  have hh := natTrailingDegree_le_natDegree (f.comp (X+C z))
  rwa [natDegree_comp,natDegree_X_add_C z,mul_one] at hh

theorem Clock.at_factor (e : Clock m n f h c)
    {g : Polynomial K} {k : ℕ} (he : f = (X-C z)^k*g) :
    (m : Polynomial K)*h*((k : Polynomial K)*g+(X-C z)*derivative g) - (n : Polynomial K)*(X-C z)*g*derivative h =
      C c * (X-C z)*g := by
  have hn := pow_ne_zero k (X_sub_C_ne_zero z)
  apply mul_left_cancel₀ hn
  have hd : (X-C z) * derivative f =
      (X-C z)^k * ((k : Polynomial K)*g+(X-C z)*derivative g) := by
    rw [he,derivative_mul,mul_add,← mul_assoc,scaled_derivative_pow,derivative_X_sub_C]
    ring
  calc
    _ = (m : Polynomial K)*h*((X-C z)*derivative f) - (n : Polynomial K)*(X-C z)*f*derivative h := by
      rw [hd,he]
      ring
    _ = (X-C z)*((m : Polynomial K)*h*derivative f - (n : Polynomial K)*f*derivative h) := by ring
    _ = _ := by rw [e.eqn,he]; ring

variable [CharZero K]

theorem Clock.at_root (e : Clock m n f h c) (hr : f.IsRoot z) :
    h.IsRoot z ∧ ((m:K)*f.rootMultiplicity z - n) * (derivative h).eval z = c := by
  obtain ⟨g,he,hg⟩ := order_factor e.nz z
  have hk := (rootMultiplicity_pos e.nz).mpr hr
  have he' := e.at_factor he
  have hr' : h.eval z = 0 := by
    have h₀ := congrArg (eval z) he'
    simp only [eval_sub,eval_add,eval_mul,eval_natCast,eval_X,eval_C,sub_self,
      zero_mul,mul_zero,add_zero,sub_zero] at h₀
    have hm : (m:K) ≠ 0 := Nat.cast_ne_zero.mpr e.pos.ne'
    have hk' : (f.rootMultiplicity z:K) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h₀).resolve_right
      (mul_ne_zero hk' hg))).resolve_left hm
  refine ⟨hr',?_⟩
  obtain ⟨l,hl⟩ := dvd_iff_isRoot.mpr (show h.IsRoot z from hr')
  have h₁ : (m : Polynomial K)*l*((f.rootMultiplicity z : Polynomial K)*g+(X-C z)*derivative g) -
      (n : Polynomial K)*g*derivative h = C c * g := by
    apply mul_left_cancel₀ (X_sub_C_ne_zero z)
    calc
      _ = (m : Polynomial K)*h*((f.rootMultiplicity z : Polynomial K)*g+(X-C z)*derivative g) -
          (n : Polynomial K)*(X-C z)*g*derivative h := by rw [hl]; ring
      _ = _ := by rw [he']; ring
  have h₂ := congrArg (eval z) h₁
  simp only [eval_sub,eval_add,eval_mul,eval_natCast,eval_X,eval_C,sub_self,
    zero_mul,add_zero] at h₂
  have h₃ : (derivative h).eval z = l.eval z := by
    rw [hl,derivative_mul,derivative_X_sub_C]
    simp
  apply mul_right_cancel₀ hg
  rw [← h₃] at h₂
  linear_combination h₂

theorem Clock.no_resonance (e : Clock m n f h c) (z : K) :
    m*f.rootMultiplicity z ≠ n := by
  intro he
  have hk : 0 < f.rootMultiplicity z :=
    Nat.pos_of_ne_zero fun hz => e.den.ne (by rw [← he,hz,mul_zero])
  have h₁ := (e.at_root ((rootMultiplicity_pos e.nz).mp hk)).2
  rw [← Nat.cast_mul,he,sub_self,zero_mul] at h₁
  exact e.source h₁.symm

theorem Clock.degree (e : Clock m n f h c) (hf : 0 < f.natDegree)
    (hh : 1 < h.natDegree) : m*f.natDegree = n*h.natDegree := by
  have he := e.eqn
  rw [mul_assoc,mul_assoc (n:Polynomial K),
      ← C_eq_natCast,← C_eq_natCast] at he
  have hd : f.natDegree + (derivative h).natDegree =
      h.natDegree + (derivative f).natDegree := by rw [natDegree_derivative,natDegree_derivative]; omega
  have hlt : f.natDegree < h.natDegree + (derivative f).natDegree := by
    rw [natDegree_derivative]; omega
  have h₁ := congrArg (fun p : Polynomial K => p.coeff
    (h.natDegree + (derivative f).natDegree)) he
  simp only [coeff_sub,coeff_C_mul,coeff_eq_zero_of_natDegree_lt hlt,
    mul_zero] at h₁
  rw [coeff_mul_degree_add_degree,← hd,coeff_mul_degree_add_degree,
    leadingCoeff_derivative,leadingCoeff_derivative] at h₁
  have hh' := leadingCoeff_ne_zero.mpr e.nonzero
  have hf' := leadingCoeff_ne_zero.mpr e.nz
  have hc : (m:K)*f.natDegree = (n:K)*h.natDegree := by
    apply mul_right_cancel₀ (mul_ne_zero hf' hh')
    linear_combination h₁
  exact_mod_cast hc

end J2
