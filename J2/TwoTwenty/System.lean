module

public import J2.TwoTwenty.Resonance

/-! # The projective coefficient system with ten linear rows and two quadrics -/

@[expose] public section
namespace J2.TwoTwenty
open Polynomial

structure Coords (R : Type*) where
  m : R
  u : R
  y : R
  c : R
  l : R
  A : R
  w : R

variable {R : Type*} [CommRing R]

def Coords.active (p : Coords R) : Prop :=
  p.m ≠ 0 ∨ p.u ≠ 0 ∨ p.y ≠ 0 ∨ p.c ≠ 0 ∨ p.l ≠ 0 ∨ p.A ≠ 0 ∨ p.w ≠ 0

def start (n : R) (p : Coords R) (i : R) :=
  p.m*headTerm n i+(21-5*i)*p.A

def middle (n v : R) (p : Coords R) (i : R) :=
  p.u*midTerm n v i+(22-5*i)*p.w

def finish (v : R) (p : Coords R) (i : R) :=
  p.y*endTerm v i+p.c*gapTerm i

def row (n v : R) (k h : ℕ → R) (p : Coords R) (i : ℕ) :=
  start n p (i+2)*k (i+2)+middle n v p (i+1)*k (i+1)+finish v p i*k i+
    p.l*resonance k h i

def entry1 (n v : R) (k : ℕ → R) (p : Coords R) :=
  n*p.m*k 1-v*p.u

def entry2 (n v : R) (k : ℕ → R) (p : Coords R) :=
  2*n*p.m*k 2+((1-v)*p.u-entry1 n v k p)*k 1

def entry3 (n v : R) (k : ℕ → R) (p : Coords R) :=
  3*n*p.m*k 3+((2-v)*p.u-entry1 n v k p)*k 2-entry2 n v k p*k 1

def entry4 (n v : R) (k : ℕ → R) (p : Coords R) :=
  4*n*p.m*k 4+((3-v)*p.u-entry1 n v k p)*k 3-entry2 n v k p*k 2-entry3 n v k p*k 1

/-- Homogenizing the square of the first prefix coefficient as a linear form
keeps the fourth-order condition quadratic even at the hyperplane m = 0. -/
def squared (n v : R) (k : ℕ → R) (p : Coords R) :=
  (n*k 1)^2*p.m-2*(n*k 1)*v*p.u+v^2*p.y

def fourthForm (n v : R) (k : ℕ → R) (p : Coords R) :=
  let t := squared n v k p
  let b := entry2 n v k p
  p.c^2+(3*b-6*t)*p.c-p.m*entry4 n v k p+6*entry1 n v k p*entry3 n v k p+
    3*b^2-15*t*b+5*t^2

structure System (n v : R) (k h : ℕ → R) (p : Coords R) : Prop where
  unit : k 0 = 1
  square : p.m*p.y = p.u^2
  fourth : fourthForm n v k p = 0
  zero : start n p 0 = 0
  one : start n p 1*k 1+middle n v p 0 = 0
  rows : ∀ i < 8, row n v k h p i = 0

def point (a c l A w : R) : Coords R := ⟨1,a,a^2,c,l,A,w⟩

variable {K : Type*} [Field K] [CharZero K] {a c L : K} {k b T Z : Polynomial K}
local notation "N" => (3/13:K)
local notation "V" => (9/2:K)

set_option maxHeartbeats 700000 in
theorem Root.entries (h : Root k a c b T) (l A w : K) :
    let p := point a c l A w
    entry1 N V k.coeff p = b.coeff 1 ∧ entry2 N V k.coeff p = b.coeff 2 ∧
    entry3 N V k.coeff p = b.coeff 3 ∧ entry4 N V k.coeff p = b.coeff 4 := by
  intro p
  have h₀ : k.coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero,h.unit]
  have he (i : ℕ) (hi : i < 4) := X_pow_dvd_iff.mp h.first (i+1) (by omega)
  simp only [coeff_add,transport_succ,mul_row] at he
  have h₁ := he 0 (by decide)
  have h₂ := he 1 (by decide)
  have h₃ := he 2 (by decide)
  have h₄ := he 3 (by decide)
  norm_num [Finset.sum_range_succ,h₀,h.origin] at h₁ h₂ h₃ h₄
  have hu : p.u = a := rfl
  have hm : p.m = 1 := rfl
  have he₁ : entry1 N V k.coeff p = b.coeff 1 := by
    rw [entry1,hu,hm]
    linear_combination -h₁
  have he₂ : entry2 N V k.coeff p = b.coeff 2 := by
    rw [entry2,hu,hm,he₁]
    linear_combination -h₂
  have he₃ : entry3 N V k.coeff p = b.coeff 3 := by
    rw [entry3,hu,hm,he₁,he₂]
    linear_combination -h₃
  refine ⟨he₁,he₂,he₃,?_⟩
  rw [entry4,hu,hm,he₁,he₂,he₃]
  linear_combination -h₄

theorem Root.fourthForm (h : Root k a c b T) (l A w : K) :
    TwoTwenty.fourthForm N V k.coeff (point a c l A w) = 0 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h.entries l A w
  have hs : squared N V k.coeff (point a c l A w) = (b.coeff 1)^2 := by
    rw [← h₁,squared,entry1,point]
    ring
  simp only [TwoTwenty.fourthForm,hs,h₁,h₂,h₃,h₄]
  have ht := h.fourth
  unfold quartic at ht
  simp only [point]
  linear_combination ht

theorem Root.system (h : Root k a c b T) (he : T = C L*k^5+X^21*Z) :
    System N V k.coeff (k^5).coeff (point a c L (Z.coeff 0) (Z.coeff 1)) := by
  have hz : k.coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero,h.unit]
  have hw (i : ℕ) (hi : i < 10) : (free k Z).coeff i+
      (correction c k (horizontal a) (verticalPart a)).coeff i = 0 := by
    rw [← coeff_add]
    exact X_pow_dvd_iff.mp (h.ten he) i hi
  refine ⟨hz,one_mul _,h.fourthForm _ _ _,?_,?_,?_⟩
  · have hh := hw 0 (by decide)
    rw [free_coeff,correction_zero] at hh
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nat.sub_zero,
      Nat.cast_zero,hz] at hh
    simp only [start,point]
    linear_combination hh
  · have hh := hw 1 (by decide)
    rw [free_coeff,correction_one] at hh
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nat.sub_zero,Nat.sub_self,
      Nat.cast_zero,Nat.cast_one,hz] at hh
    simp only [start,middle,point]
    linear_combination hh
  · intro i hi
    have hh := hw (i+2) (by omega)
    rw [h.free_more he,correction_more] at hh
    simp only [row,start,middle,finish,point,gapTerm]
    linear_combination hh

theorem Scalar.system {r : ℕ} {f : Polynomial K} (h : Scalar r f a c b T) (hk : GD.Jet 1 r 31 f k) :
    ∃ l A w, System N V k.coeff (k^5).coeff (point a c l A w) := by
  have hr := h.root hk
  obtain ⟨Z,he⟩ := hr.split
  exact ⟨_,_,_,hr.system he⟩

end J2.TwoTwenty
