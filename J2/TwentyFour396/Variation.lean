module

public import J2.GD.Jet.Shifted

/-! # The first three variations at the sevenfold orbit

The determinant of a variation satisfies a shifted Euler equation. The
odd layers have no integral resonance. The second has the shear X³ f²,
which drops out of the equation for the smaller polynomial. -/

@[expose] public section
noncomputable section
namespace J2.TwentyFour396
open Polynomial GD

variable {K : Type*} [Field K] {f g p q D : K[X]} {k h a : K} {m n : ℕ}

def entry (i j : ℕ) (f g : K[X]) : K[X] :=
  (i-6 : K[X])*f*(12*g-GD.radial g) - (j-8 : K[X])*(9*f-GD.radial f)*g

def linear (n : ℕ) (f g p q : K[X]) := entry n 0 p g + entry 0 n f q

def det (f g p q : K[X]) := 3*f*q-4*p*g

structure Corner (f g : K[X]) (k : K) : Prop where
  f0 : f.coeff 0 = 1
  g0 : g.coeff 0 = 1
  df : f.natDegree = 7
  dg : g.natDegree = 9
  nz : k ≠ 0
  eqn : 3*f*GD.radial g-4*GD.radial f*g = C k*X^16

namespace Corner

theorem of_entry (hf : f.coeff 0 = 1) (hg : g.coeff 0 = 1)
    (df : f.natDegree ≤ 7) (dg : g.natDegree ≤ 9) (hk : k ≠ 0)
    (he : entry 0 0 f g = 2*C k*X^16) [CharZero K] : Corner f g k := by
  have hh : 3*f*GD.radial g-4*GD.radial f*g = C k*X^16 := by
    unfold entry at he
    simp only [Nat.cast_zero] at he
    apply mul_left_cancel₀ (show (2:K[X]) ≠ 0 by norm_num)
    linear_combination he
  have hd : (theta 4 3 f g).natDegree = 16 := by
    rw [show theta 4 3 f g = -(C k*X^16) by unfold theta; push_cast; linear_combination -hh,
      natDegree_neg,natDegree_C_mul hk,natDegree_X_pow]
  have := theta_le 4 3 f g
  exact ⟨hf,hg,by omega,by omega,hk,hh⟩

theorem base (c : Corner f g k) :
    theta 4 3 f g = C (-k)*X^16 := by
  rw [theta,map_neg]
  push_cast
  linear_combination -c.eqn

private theorem identity (c : Corner f g k) (p q : K[X]) (hm : m+n = 14) :
    theta m 6 f (det f g p q) + (↑(9*n : ℕ) : K[X])*(f*det f g p q) =
      (m:K[X])*C k*X^16*p - 3*f*linear n f g p q := by
  have hu : (m:K[X])+n = 14 := by rw [← Nat.cast_add,hm]; norm_num
  have he := c.eqn
  rw [theta,linear,entry,entry,det]
  simp only [GD.radial,derivative_sub,derivative_mul,derivative_ofNat] at he ⊢
  push_cast
  linear_combination (m:K[X])*p*he +
    (3*f*q*X*derivative f-3*f*p*X*derivative g)*hu

private theorem low (c : Corner f g k) (hm : m+n = 14) (hp : p.coeff 0 = 0)
    (he : X^17 ∣ linear n f g p q) :
    X^17 ∣ theta m 6 f (det f g p q) + (↑(9*n : ℕ) : K[X])*(f*det f g p q) := by
  rw [c.identity p q hm]
  refine dvd_sub ?_ (dvd_mul_of_dvd_right he _)
  obtain ⟨u,hu⟩ := X_dvd_iff.mpr hp
  exact ⟨m*C k*u,by rw [hu]; ring⟩

theorem bound (c : Corner f g k) {r s : ℕ} (hp : p.natDegree ≤ r) (hq : q.natDegree ≤ s) :
    (det f g p q).natDegree ≤ max (7+s) (r+9) := by
  rw [det,mul_assoc,mul_assoc (4:K[X]),← map_ofNat (C : K →+* K[X]) 3,
    ← map_ofNat (C : K →+* K[X]) 4]
  exact (natDegree_sub_le ..).trans (max_le_max
    ((natDegree_C_mul_le ..).trans (natDegree_mul_le.trans (Nat.add_le_add c.df.le hq)))
    ((natDegree_C_mul_le ..).trans (natDegree_mul_le.trans (Nat.add_le_add hp c.dg.le))))

variable [CharZero K]

private theorem odd_low (hf : f.coeff 0 = 1) (hn : n = 1 ∨ n = 3)
    (he : X^17 ∣ theta m 6 f D + (↑(9*n : ℕ) : K[X])*(f*D)) : X^17 ∣ D := by
  apply X_pow_dvd_iff.mpr
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    have ht := X_pow_dvd_iff.mp he i hi
    rw [coeff_add,theta_sum,coeff_natCast_mul,coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j l => f.coeff j*D.coeff l),
      Finset.mul_sum,← Finset.sum_add_distrib,Finset.sum_eq_single_of_mem 0 (by simp)] at ht
    · have ha : (↑(9*n:ℕ) : K) - 6*i ≠ 0 := by
        rw [sub_ne_zero]
        exact_mod_cast (show 9*n ≠ 6*i by omega)
      apply (mul_eq_zero.mp (show (↑(9*n:ℕ)-6*(i:K))*D.coeff i = 0 from ?_)).resolve_left ha
      rw [Nat.cast_zero,Nat.sub_zero,hf] at ht
      push_cast at ht ⊢
      linear_combination ht
    intro j hj hj'
    have := Finset.mem_range.mp hj
    rw [ih _ (by omega) (by omega)]
    ring

theorem first (c : Corner f g k) (hp : p.coeff 0 = 0)
    (dp : p.natDegree ≤ 7) (dq : q.natDegree ≤ 9)
    (he : linear 1 f g p q = 0) : p = 0 ∧ q = 0 := by
  have hm : 13+1=14 := rfl
  have hD := odd_low c.f0 (n := 1) (Or.inl rfl) (c.low hm hp (by rw [he]; exact dvd_zero _))
  have hd : det f g p q = 0 := by
    by_contra hn
    have ha := natDegree_le_of_dvd hD hn
    rw [natDegree_X_pow] at ha
    exact (by decide : ¬17 ≤ max (7+9) (7+9)) (ha.trans (c.bound dp dq))
  have hu := c.identity p q hm
  rw [he,hd] at hu
  simp only [theta,GD.radial,map_zero,mul_zero,sub_zero,add_zero] at hu
  have h₁ : p = 0 := (mul_eq_zero.mp hu.symm).resolve_left
    (mul_ne_zero (mul_ne_zero (by norm_num) (C_ne_zero.mpr c.nz)) (pow_ne_zero _ X_ne_zero))
  rw [det,h₁,mul_zero,zero_mul,sub_zero] at hd
  have hf : f ≠ 0 := by intro hz; have := c.f0; simp [hz] at this
  exact ⟨h₁,(mul_eq_zero.mp hd).resolve_left (mul_ne_zero (by norm_num) hf)⟩

theorem second (c : Corner f g k) (hp : p.coeff 0 = 0)
    (dp : p.natDegree ≤ 7) (dq : q.natDegree ≤ 10)
    (he : linear 2 f g p q = 0) :
    ∃ b : K, p = C b*X*(7*f-GD.radial f) := by
  have hm : 12+2=14 := rfl
  have hD : X^17 ∣ shifted (2*6) 6 3 f (det f g p q) :=
    c.low hm hp (by rw [he]; exact dvd_zero _)
  obtain ⟨a,l,hl⟩ := shifted_integral (by decide) (c.f0.trans_ne one_ne_zero) hD (by rw [c.df])
    (c.bound dp dq)
  let b := -a/k
  have hb : C a = -(C b*C k) := by rw [← map_mul,show b*k = -a from div_mul_cancel₀ _ c.nz,
    map_neg,neg_neg]
  have hu := c.identity p q hm
  rw [he,hl,hb] at hu
  simp only [theta,GD.radial,derivative_add,derivative_mul,derivative_C,derivative_neg,
    derivative_pow,derivative_X] at hu
  norm_num [map_ofNat] at hu
  refine ⟨b,?_⟩
  apply mul_left_cancel₀ (show 12*C k*X^16 ≠ (0:K[X]) from
    mul_ne_zero (mul_ne_zero (by norm_num) (C_ne_zero.mpr c.nz)) (pow_ne_zero _ X_ne_zero))
  rw [GD.radial]
  linear_combination -hu

theorem third (c : Corner f g k) (hp : p.coeff 0 = 0)
    (dp : p.natDegree ≤ 8) (dq : q.natDegree ≤ 10)
    (he : linear 3 f g p q = -2*C k*C h*X^17) :
    ∃ b : K, 11*p = X*((75*C b-6*C h)*f-11*C b*GD.radial f) := by
  have hm : 11+3=14 := rfl
  have hD := odd_low c.f0 (n := 3) (Or.inr rfl) (c.low hm hp (by rw [he]; exact dvd_mul_left ..))
  let a := (det f g p q).coeff 17
  have hd : det f g p q = C a*X^17 := by
    ext i
    rw [coeff_C_mul,coeff_X_pow]
    split
    · subst i; rw [mul_one]
    next hi =>
      rw [mul_zero]
      have ht : (det f g p q).natDegree ≤ 17 := c.bound dp dq
      rcases lt_or_gt_of_ne hi with hl|hl
      · exact X_pow_dvd_iff.mp hD i hl
      · exact coeff_eq_zero_of_natDegree_lt (by omega)
  let b := -a/k
  have hb : C a = -(C b*C k) := by rw [← map_mul,show b*k = -a from div_mul_cancel₀ _ c.nz,
    map_neg,neg_neg]
  have hu := c.identity p q hm
  rw [he,hd,hb] at hu
  simp only [theta,GD.radial,derivative_mul,derivative_C,derivative_neg,
    derivative_pow,derivative_X] at hu
  norm_num [map_ofNat] at hu
  refine ⟨b,?_⟩
  apply mul_left_cancel₀ (mul_ne_zero (C_ne_zero.mpr c.nz)
    (pow_ne_zero 16 (X_ne_zero (R := K))))
  rw [GD.radial]
  linear_combination -hu

end Corner
end J2.TwentyFour396
