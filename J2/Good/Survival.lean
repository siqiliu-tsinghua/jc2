module

public import J2.Good.Balance
public import J2.GD.Orders
public import J2.Univariate.Change

/-! # Survival of a monomial Euler equation below the residue characteristic -/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.Good

variable {K : Type*} [Field K] {f g l : Polynomial K} {m n q p : ℕ} {z : K}

/-- The order of an inhomogeneous term can exceed the expected order only
if the two logarithmic derivatives have the same residue. -/
theorem bracket_order (hg : g ≠ 0) (hl : l ≠ 0) (hz : z ≠ 0)
    (hd : (X-C z)^(g.rootMultiplicity z+l.rootMultiplicity z) ∣ bracket n 1 g l) :
    (n:K)*g.rootMultiplicity z = (l.rootMultiplicity z:K) := by
  obtain ⟨u,hu,hu'⟩ := order_factor hg z
  obtain ⟨v,hv,hv'⟩ := order_factor hl z
  obtain ⟨s,hs⟩ := hd
  let T := X-C z
  let i := g.rootMultiplicity z
  let j := l.rootMultiplicity z
  let U := (i:Polynomial K)*u+T*derivative u
  let V := (j:Polynomial K)*v+T*derivative v
  have hU : T*derivative g = T^i*U := at_order_derivative hu
  have hV : T*derivative l = T^j*V := at_order_derivative hv
  change g = T^i*u at hu
  change l = T^j*v at hv
  change bracket n 1 g l = T^(i+j)*s at hs
  have he : X*((n:Polynomial K)*U*v-u*V) = T*s := by
    apply mul_left_cancel₀ (pow_ne_zero (i+j) (show T ≠ 0 from X_sub_C_ne_zero _))
    calc
      _ = X*((n:Polynomial K)*(T*derivative g)*l-g*(T*derivative l)) := by
        rw [hU,hV,hu,hv,pow_add]
        ring
      _ = T*bracket n 1 g l := by rw [bracket,Nat.cast_one]; ring
      _ = _ := by rw [hs]; ring
  have hx := congrArg (eval z) he
  simp only [U,V,T,eval_mul,eval_natCast,eval_add,eval_sub,eval_X,eval_C,
    sub_self,zero_mul,add_zero] at hx
  apply mul_right_cancel₀ (mul_ne_zero hz (mul_ne_zero hu' hv'))
  change (n:K)*i*_ = (j:K)*_
  linear_combination hx

theorem cast_inj_below [CharP K p] {i j : ℕ} (hi : i < p) (hj : j < p)
    (h : (i:K) = (j:K)) : i = j := by
  have he := (CharP.natCast_eq_natCast K p).mp h
  exact (Nat.mod_eq_of_lt hi).symm.trans (Eq.trans he (Nat.mod_eq_of_lt hj))

namespace Balance
variable [CharP K p]

theorem powers (h : Balance m n q f g l) (hq : 0 < q) (hl : q+l.natDegree < p)
    (hd : X^q ∣ bracket m n f g) (hs : f.natDegree+g.natDegree < q) : f^m = g^n := by
  have he := h.first
  rw [bracket_eq] at hd
  rw [bracket_eq,eq_zero_of_dvd_of_natDegree_lt hd
    (by rw [natDegree_X_pow]; exact (GD.theta_le ..).trans_lt hs),zero_mul] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (by
    rw [← C_eq_natCast]
    apply C_ne_zero.mpr
    intro hz
    exact hq.ne' (cast_inj_below (K := K) (p := p) (by omega) (by omega)
      (hz.trans Nat.cast_zero.symm))))

theorem degree (h : Balance m n q f g l) (hm : 0 < m)
    (hl : q+l.natDegree < p) (hg : n*g.natDegree < p)
    (hs : f.natDegree+g.natDegree < q) (he : f^m = g^n) :
    g.natDegree+l.natDegree ≤ (m-1)*f.natDegree := by
  by_contra! hlt
  have htop := congrArg (fun u => coeff u (g.natDegree+l.natDegree)) h.second
  simp only [coeff_sub,coeff_natCast_mul,coeff_mul_degree_add_degree,bracket_eq,
    GD.theta_top,Nat.cast_one,one_mul,coeff_eq_zero_of_natDegree_lt
      (show (f^(m-1)).natDegree < g.natDegree+l.natDegree by rw [natDegree_pow]; exact hlt),
    mul_zero] at htop
  have hv : q+l.natDegree = n*g.natDegree := by
    apply cast_inj_below (K := K) hl hg
    rw [Nat.cast_add,Nat.cast_mul]
    apply mul_right_cancel₀ (mul_ne_zero (leadingCoeff_ne_zero.mpr (ne_zero h.g0))
      (leadingCoeff_ne_zero.mpr (ne_zero h.l0)))
    linear_combination htop
  have hh := congrArg natDegree he
  rw [natDegree_pow,natDegree_pow,show m*f.natDegree = (m-1)*f.natDegree+f.natDegree
    by rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel hm]] at hh
  omega

theorem orders (h : Balance m n q f g l) (hm : 0 < m) (hl : q+l.natDegree < p)
    (hg : n*g.natDegree < p) (he : f^m = g^n) (hz : 0 < f.rootMultiplicity z) :
    (m-1)*f.rootMultiplicity z < g.rootMultiplicity z+l.rootMultiplicity z := by
  by_contra! hle
  have hf := ne_zero h.f0
  have hg' := ne_zero h.g0
  have hl' := ne_zero h.l0
  have hz' : z ≠ 0 := by
    intro h0
    have hx := (rootMultiplicity_pos hf).mp hz
    simp [IsRoot,h0,← coeff_zero_eq_eval_zero,h.f0] at hx
  have hd : (X-C z)^(g.rootMultiplicity z+l.rootMultiplicity z) ∣ bracket n 1 g l := by
    rw [show bracket n 1 g l = (q:Polynomial K)*(g*l)-(q:Polynomial K)*f^(m-1)
      by linear_combination -h.second]
    apply dvd_sub <;> apply dvd_mul_of_dvd_right
    · rw [← le_rootMultiplicity_iff (mul_ne_zero hg' hl'),
        rootMultiplicity_mul (mul_ne_zero hg' hl')]
    · rw [← le_rootMultiplicity_iff (pow_ne_zero _ hf),order_pow hf]
      exact hle
  have hb (u : Polynomial K) (hu : u ≠ 0) : u.rootMultiplicity z ≤ u.natDegree := by
    have hh := natDegree_le_of_dvd ((le_rootMultiplicity_iff (a := z) hu).mp le_rfl) hu
    simpa using hh
  have hv : n*g.rootMultiplicity z = l.rootMultiplicity z := by
    apply cast_inj_below (K := K) ((Nat.mul_le_mul_left n (hb g hg')).trans_lt hg)
      ((hb l hl').trans_lt (by omega))
    rw [Nat.cast_mul]
    exact bracket_order hg' hl' hz' hd
  have hh := congrArg (rootMultiplicity z) he
  rw [order_pow hf,order_pow hg',
    show m*f.rootMultiplicity z = (m-1)*f.rootMultiplicity z+f.rootMultiplicity z
      by rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel hm]] at hh
  omega

end Balance

/-- Below the characteristic bound, a drop in the total degree forces
all three reduced polynomials to be constant. -/
theorem Balance.rigid [CharP K p] [IsAlgClosed K] (h : Balance m n q f g l)
    (hm : 0 < m) (hq : 0 < q) (hl : q+l.natDegree < p) (hg : n*g.natDegree < p)
    (hd : X^q ∣ bracket m n f g) (hs : f.natDegree+g.natDegree < q) :
    f = 1 ∧ g = 1 ∧ l = 1 := by
  classical
  have he := h.powers hq hl hd hs
  have hb := h.degree hm hl hg hs he
  have hf := ne_zero h.f0
  have hgl := mul_ne_zero (ne_zero h.g0) (ne_zero h.l0)
  have hone : f = 1 := by
    by_contra hn
    obtain ⟨z,_,hz⟩ := get_root h.f0 hn
    have hdv : (X-C z)*f^(m-1) ∣ g*l := by
      apply GD.dvd_of_orders (mul_ne_zero (X_sub_C_ne_zero _) (pow_ne_zero _ hf))
      intro x
      rw [rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero _) (pow_ne_zero _ hf)),
        rootMultiplicity_X_sub_C,order_pow hf,rootMultiplicity_mul hgl]
      by_cases hx : 0 < f.rootMultiplicity x
      · have ho := h.orders hm hl hg he hx
        split <;> omega
      have hn : x ≠ z := by rintro rfl; contradiction
      simp [hn,Nat.eq_zero_of_not_pos hx]
    have ht := natDegree_le_of_dvd hdv hgl
    rw [natDegree_mul (X_sub_C_ne_zero _) (pow_ne_zero _ hf),natDegree_X_sub_C,
      natDegree_pow,natDegree_mul (ne_zero h.g0) (ne_zero h.l0)] at ht
    omega
  rw [hone,natDegree_one,mul_zero] at hb
  exact ⟨hone,by rw [eq_C_of_natDegree_eq_zero (show g.natDegree = 0 by omega),h.g0,map_one],
    by rw [eq_C_of_natDegree_eq_zero (show l.natDegree = 0 by omega),h.l0,map_one]⟩

end J2.Good
