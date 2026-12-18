module

public import J2.Orbit360.ReturnAxis
public import J2.AxisFour.Axis

/-! # Upper coefficients of the axis polynomials -/

@[expose] public section
noncomputable section
namespace J2.Orbit360
open Polynomial

namespace Quint
variable {K : Type*} [Field K] {p q r u w v f g l h P Q R S T : K[X]}
    {a b c d e t z : K} {n m i j k s : ℕ}

def Cap (n i : ℕ) (p : K[X]) : Prop := p ≠ 0 → p.natDegree+i ≤ n

namespace Cap

theorem zero : Cap n i (0 : K[X]) := fun h => (h rfl).elim

theorem low (h : p.natDegree+i ≤ n) : Cap n i p := fun _ => h

theorem le (h : Cap n i p) (h₀ : n ≤ m) (h₁ : j ≤ i) : Cap m j p := by
  intro hn
  have := h hn
  omega

theorem degree (h : Cap n i p) (ht : n ≤ m+i) : p.natDegree ≤ m := by
  by_cases hn : p = 0
  · simp [hn]
  have := h hn
  omega

theorem mul (hp : Cap n i p) (hq : Cap m j q) : Cap (n+m) (i+j) (p*q) := by
  intro hn
  have := hp (left_ne_zero_of_mul hn)
  have := hq (right_ne_zero_of_mul hn)
  have hl := natDegree_mul_le (p := p) (q := q)
  omega

theorem add (hp : Cap n i p) (hq : Cap n i q) : Cap n i (p+q) := by
  by_cases ha : p = 0
  · rwa [ha,zero_add]
  by_cases hb : q = 0
  · rwa [hb,add_zero]
  intro _
  have := hp ha
  have := hq hb
  have := natDegree_add_le p q
  omega

theorem neg (hp : Cap n i p) : Cap n i (-p) := by
  intro hn
  simpa using hp (neg_ne_zero.mp hn)

theorem sub (hp : Cap n i p) (hq : Cap n i q) : Cap n i (p-q) := by
  simpa only [sub_eq_add_neg] using hp.add hq.neg

theorem half [CharZero K] (hp : Cap n i (2*p)) : Cap n i p := by
  intro hn
  have he : (2:K[X]) ≠ 0 := by norm_num
  simpa [natDegree_mul he hn] using hp (mul_ne_zero he hn)

end Cap

structure Head (p : K[X]) (n : ℕ) (z : K) : Prop where
  bound : p.natDegree ≤ n
  top : p.coeff n = z

namespace Head

theorem at_degree (h : p.natDegree = n) : Head p n (p.coeff n) := ⟨h.le,rfl⟩

theorem lower (h : p.natDegree < n) : Head p n 0 :=
  ⟨h.le,coeff_eq_zero_of_natDegree_lt h⟩

theorem add (hp : Head p n a) (hq : Head q n b) : Head (p+q) n (a+b) :=
  ⟨(natDegree_add_le ..).trans (max_le hp.bound hq.bound),by rw [coeff_add,hp.top,hq.top]⟩

theorem sub (hp : Head p n a) (hq : Head q n b) : Head (p-q) n (a-b) :=
  ⟨(natDegree_sub_le ..).trans (max_le hp.bound hq.bound),by rw [coeff_sub,hp.top,hq.top]⟩

theorem mul (hp : Head p n a) (hq : Head q m b) : Head (p*q) (n+m) (a*b) :=
  ⟨natDegree_mul_le.trans (Nat.add_le_add hp.bound hq.bound),
    by rw [coeff_mul_add_eq_of_natDegree_le hp.bound hq.bound,hp.top,hq.top]⟩

theorem pow (hp : Head p n a) (j : ℕ) : Head (p^j) (j*n) (a^j) :=
  ⟨by rw [natDegree_pow]; exact Nat.mul_le_mul_left j hp.bound,
    by rw [coeff_pow_of_natDegree_le hp.bound,hp.top]⟩

theorem scale (hp : Head p n a) (b : K) : Head (C b*p) n (b*a) :=
  ⟨(natDegree_C_mul_le ..).trans hp.bound,by rw [coeff_C_mul,hp.top]⟩

theorem deriv (hp : Head p (n+1) a) : Head (derivative p) n (a*(n+1)) := by
  refine ⟨(natDegree_derivative_le _).trans (by have := hp.bound; omega),?_⟩
  rw [coeff_derivative,hp.top]

theorem exact_degree (hp : Head p n a) (ha : a ≠ 0) : p.natDegree = n :=
  le_antisymm hp.bound (le_natDegree_of_ne_zero (hp.top.trans_ne ha))

theorem vanishes (hp : Head p n a) (h : p = 0) : a = 0 :=
  hp.top.symm.trans (by rw [h,coeff_zero])

theorem const (a : K) : Head (C a) 0 a := ⟨by simp,by simp⟩

theorem variable_head : Head (X : K[X]) 1 1 := ⟨natDegree_X.le,by simp⟩

end Head

inductive Near (p q : K[X]) : K[X] → Prop
  | base : Near p q (q^3-p^5)
  | sub {r : K[X]} {i j : ℕ} : Near p q r → 6*i+10*j ≤ 28 → (z : K) →
      Near p q (r-C z*(p^i*q^j))

theorem near_border {P Q : Plane K} {F : ℕ → Plane K → Plane K → Plane K}
    (h : CommonRow.Expansion 3 5 F) :
    Near (border P) (border Q) (border (F 0 P Q)) := by
  induction h with
  | base => simp only [map_sub,map_pow]; exact .base
  | @sub F i j k _ hk he a ih =>
    simp only [mul_zero,pow_zero,one_mul,map_sub,map_mul,border_C,map_pow]
    exact ih.sub (by omega) a

end Quint

end J2.Orbit360
