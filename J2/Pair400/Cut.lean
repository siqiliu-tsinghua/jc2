module

public import J2.Pair400.Mark

/-! # 首修正之差的十项确定两边的对数导数 -/

@[expose] public section
noncomputable section
namespace J2.Pair400
open Polynomial TwoTwenty
open scoped Classical

variable {K : Type*} [Field K] {a b c d e u v w t z J : K}
    {f g k l F G H I U V W Z : K[X]} {i j r s m n N : ℕ}

open GD
local notation "L" => Good.linear

/-- A common divisor of the polynomial and its Euler derivative. The only
case with a five-degree gap is the full mixed pair (24,11). -/
structure Cut (f P : K[X]) : Prop where
  nz : f ≠ 0
  unit : P.eval 0 ≠ 0
  left : P ∣ f
  right : P ∣ GD.radial f
  gap : f.natDegree ≤ P.natDegree+4 ∨
    f.natDegree = 36 ∧ f.natDegree = P.natDegree+5

theorem Cut.small (hf : f ≠ 0) (hd : f.natDegree ≤ 3) : Cut f 1 :=
  ⟨hf,by simp,one_dvd _,one_dvd _,Or.inl (by omega)⟩

theorem Cut.cancel (hf : Cut f F) (hg : Cut g G) (h : Agree 10 f g) :
    theta 1 1 f g = 0 := by
  have hx : X^10 ∣ theta 1 1 f g := by
    have hw := theta_dvd (m := 1) (n := 1) (f := f)
      (show X^10 ∣ g-f from h.symm)
    rwa [theta_sub,show theta 1 1 f f = 0 by rw [theta_eq]; ring,sub_zero] at hw
  have hfg : F*G ∣ theta 1 1 f g := dvd_sub
    (dvd_mul_of_dvd_right (mul_dvd_mul hf.right hg.left) _)
    (dvd_mul_of_dvd_right (mul_dvd_mul hf.left hg.right) _)
  have eu : (F*G).eval 0 ≠ 0 := by rw [eval_mul]; exact mul_ne_zero hf.unit hg.unit
  have hn : F*G ≠ 0 := fun he => eu (by rw [he,eval_zero])
  have ht : F*G*X^10 ∣ theta 1 1 f g := by
    obtain ⟨p,hp⟩ := hfg
    rw [hp] at hx ⊢
    exact mul_dvd_mul_left _ ((xpow_cancel eu).mp hx)
  by_contra he
  have hb := natDegree_le_of_dvd ht he
  rw [natDegree_mul hn (pow_ne_zero _ X_ne_zero),
    natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),natDegree_X_pow] at hb
  have hm := theta_le 1 1 f g
  rcases hf.gap with hF|⟨hF,dF⟩ <;> rcases hg.gap with hG|⟨hG,dG⟩ <;> try omega
  have := theta_drop (m := 1) (n := 1) (f := f) (g := g) (by omega) (by omega)
  omega

theorem Cut.orders [CharP K 31] (hf : Cut f F) (hg : Cut g G) (h : Agree 10 f g) (x : K) :
    f.rootMultiplicity x % 31 = g.rootMultiplicity x % 31 := by
  have hw := hf.cancel hg h
  rw [theta_eq,mul_eq_zero] at hw
  have he := sub_eq_zero.mp (hw.resolve_left X_ne_zero)
  rw [mul_right_comm] at he
  simpa using Good.orders 31 1 1 hf.nz hg.nz he x

theorem degree_L (ha : a ≠ 0) : (L a).natDegree = 1 := by
  rw [Good.linear,add_comm,natDegree_add_eq_left_of_natDegree_lt] <;>
    simp [natDegree_C_mul ha]

theorem degree_L_le (a : K) : (L a).natDegree ≤ 1 := by
  by_cases ha : a = 0
  · simp [Good.linear,ha]
  exact (degree_L ha).le

theorem bin_ne (m n : ℕ) (a b : K) : bin m n a b ≠ 0 := Good.ne_zero (bin_unit ..)

theorem bin_degree (m n : ℕ) (a b : K) :
    (bin m n a b).natDegree = m*(L a).natDegree+n*(L b).natDegree := by
  rw [bin,natDegree_mul (pow_ne_zero _ (Good.linear_ne _))
    (pow_ne_zero _ (Good.linear_ne _)),natDegree_pow,natDegree_pow]

theorem bin_dvd (m n : ℕ) (a b : K) (p : K[X]) :
    bin (m-1) (n-1) a b ∣ bin m n a b*p ∧
    bin (m-1) (n-1) a b ∣ GD.radial (bin m n a b*p) := by
  have ha := pow_dvd_pow (L a) (Nat.sub_le m 1)
  have hb := pow_dvd_pow (L b) (Nat.sub_le n 1)
  have hh := mul_dvd_mul ha hb
  refine ⟨dvd_mul_of_dvd_left hh _,dvd_mul_of_dvd_right ?_ _⟩
  rw [derivative_mul]
  refine dvd_add (dvd_mul_of_dvd_left ?_ _) (dvd_mul_of_dvd_left hh _)
  rw [bin,bin,derivative_mul,derivative_pow,derivative_pow]
  exact dvd_add (mul_dvd_mul (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) hb)
    (mul_dvd_mul ha (dvd_mul_of_dvd_left (dvd_mul_left _ _) _))

theorem Mark.cut (hm : Mark K m n a b) (hp : f ≠ 0) (hd : f.natDegree ≤ 3) :
    Cut (bin (m-1) (n-1) a b*f) (bin (m-1-1) (n-1-1) a b) := by
  obtain ⟨hl,hr⟩ := bin_dvd (m-1) (n-1) a b f
  refine ⟨mul_ne_zero (bin_ne _ _ _ _) hp,by rw [← coeff_zero_eq_eval_zero,bin_unit]; exact one_ne_zero,
    hl,hr,?_⟩
  rw [natDegree_mul (bin_ne _ _ _ _) hp,bin_degree,bin_degree,degree_L hm.ne]
  cases hm with
  | ten => left; simp; omega
  | two => left; simp; omega
  | mixed _ _ _ hb => rw [degree_L hb]; omega

end J2.Pair400
