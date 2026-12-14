module

public import J2.GD.Orders
public import J2.Good.PrimeProduct

/-! # The product equation of a clock with one heavy root -/

@[expose] public section
noncomputable section
namespace J2
open Polynomial

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {g T f S : Polynomial K} {m n k p : ℕ}

/-- Dividing out a distinguished heavy root and the simple roots leaves
a product equation of total weighted degree mk−n when n=m+1. -/
theorem Clock.simple_tail (h : Clock m n f S 1) (hn : n = m+1)
    (hp : p+n = m*k) (hk : 0 < k) (hf : f = X^k*g) (hg : g.eval 0 ≠ 0)
    (hd : 0 < g.natDegree) (hs : ∀ z : K, z ≠ 0 → f.rootMultiplicity z ≤ 1) :
    ∃ T : Polynomial K, g.natDegree+n*T.natDegree = p ∧
      X*(derivative g*T+(n:Polynomial K)*g*derivative T) = (p:Polynomial K)*g*T-1 := by
  have hg' : g ≠ 0 := by intro he; exact hg (by rw [he,eval_zero])
  have hz : X*g ∣ f := by
    rw [hf]
    exact mul_dvd_mul (dvd_pow_self _ hk.ne') (dvd_refl _)
  have h₁ : X*g ∣ S := by
    apply GD.dvd_of_orders (mul_ne_zero X_ne_zero hg')
    intro z
    by_cases ht : (X*g).IsRoot z
    · have ha := (rootMultiplicity_pos h.nonzero).mpr
        (h.at_root (dvd_iff_isRoot.mp ((dvd_iff_isRoot.mpr ht).trans hz))).1
      by_cases he : z = 0
      · subst z
        rw [rootMultiplicity_mul (mul_ne_zero X_ne_zero hg'),rootMultiplicity_eq_zero hg,
          Nat.add_zero]
        exact (order_le_degree X 0).trans (by rw [natDegree_X]; exact ha)
      have he' : (X*g).rootMultiplicity z ≤ f.rootMultiplicity z :=
        (le_rootMultiplicity_iff h.nz).mpr ((pow_rootMultiplicity_dvd ..).trans hz)
      exact he'.trans ((hs _ he).trans ha)
    rw [rootMultiplicity_eq_zero ht]
    omega
  obtain ⟨T,hT⟩ := h₁
  have ht : T ≠ 0 := right_ne_zero_of_mul (hT ▸ h.nonzero)
  have hd' := natDegree_mul (mul_ne_zero X_ne_zero hg') ht
  rw [← hT,natDegree_X_mul hg'] at hd'
  have hd₀ := natDegree_mul (pow_ne_zero k X_ne_zero) hg'
  rw [← hf,natDegree_X_pow] at hd₀
  refine ⟨T,?_,?_⟩
  · have he := h.degree (by omega) (by omega)
    rw [hd₀,hd',mul_add,← hp,hn] at he
    rw [hn]
    ring_nf at he ⊢
    omega
  have he := h.at_factor (z := 0) (g := g) (k := k) (by simpa using hf)
  rw [map_zero,sub_zero,map_one,hT,derivative_mul,derivative_mul,derivative_X] at he
  have he' : (p:Polynomial K)+n = m*(k:Polynomial K) := by exact_mod_cast hp
  have hn' : (n:Polynomial K) = m+1 := by exact_mod_cast hn
  apply mul_left_cancel₀ (mul_ne_zero X_ne_zero hg')
  linear_combination -he - X*g^2*T*he' - X^2*g*T*derivative g*hn'

/-- The derivative of the simple factor is nonzero at a heavy root
whenever the excess mk−n is prime and larger than the simple degree. -/
theorem Clock.prime_tail (h : Clock m n f S 1) (hn : n = m+1)
    (hp : p+n = m*k) (hp' : p.Prime) (hk : 0 < k)
    (hf : f = X^k*g) (hg : g.eval 0 ≠ 0) (hd : 0 < g.natDegree) (hu : g.natDegree < p)
    (hs : ∀ z : K, z ≠ 0 → f.rootMultiplicity z ≤ 1) : g.coeff 1 ≠ 0 := by
  obtain ⟨T,ht,he⟩ := h.simple_tail hn hp hk hf hg hd hs
  let a := (g.eval 0)⁻¹
  let b := (p:K)*g.eval 0
  have h₀ : (C a*g).coeff 0 = 1 := by
    rw [coeff_C_mul,coeff_zero_eq_eval_zero]
    exact inv_mul_cancel₀ hg
  have h₁ : (C b*T).coeff 0 = 1 := by
    have hh := congrArg (eval 0) he
    rw [eval_mul,eval_X,zero_mul,eval_sub,eval_mul,eval_mul,eval_natCast,eval_one,
      eq_comm,sub_eq_zero] at hh
    rwa [coeff_C_mul,coeff_zero_eq_eval_zero]
  have ha : a ≠ 0 := inv_ne_zero hg
  have hb : b ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hp'.ne_zero) hg
  have hd₀ : (C a*g).natDegree = g.natDegree := natDegree_C_mul ha
  have hd₁ : (C b*T).natDegree = T.natDegree := natDegree_C_mul hb
  have hc : C a*C b = (p:Polynomial K) := by
    rw [← map_mul,show a*b = p by dsimp [a,b]; rw [mul_left_comm,inv_mul_cancel₀ hg,mul_one],
      C_eq_natCast]
  have ht' : 0 < T.natDegree := Nat.pos_of_ne_zero fun he => by
    rw [he,mul_zero,add_zero] at ht; omega
  have hx := Good.prime_coefficient hp' h.den h₀ h₁ (by omega) (by omega)
    (by rw [hd₀,hd₁,ht]) (by
      rw [derivative_C_mul,derivative_C_mul]
      linear_combination C a*C b*he - hc)
  intro hz
  exact hx (by rw [coeff_C_mul,hz,mul_zero])

end J2
