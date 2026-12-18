module

public import J2.Eight351.Test

/-! # The values certified at each of the three points -/

@[expose] public section
noncomputable section
namespace J2.Eight351
open Polynomial
open scoped Classical

namespace Cert
open Eightfold.Mother TripleClock

variable {K : Type*} [Field K] {σ : ℕ → K}
  {M R F G : K[X]} {z w d : K} {m n j k : ℕ}

variable {b : Record} {t y u v s x a p q : K} {r : ℕ → K}

structure Parameters (t y u v z w s : K) : Prop where
  den : y = 1+t*t
  num : u = 1-t*t-12*t
  alt : v = 6-6*t*t+2*t
  first : z = y*y
  second : w = -(u*u)
  sign : s = y*u*v

structure At (b : Record) (σ : ℕ → K) (z w s x a p q : K) : Prop where
  short : (poly σ 3 b.light).eval x = s*s*p
  first : (poly σ 6 b.left).eval x = s^6*p
  second : (poly σ 6 b.right).eval x = s^6*q
  firstSlope : (3*x*x-2*(z+w)*x+z*w)*(derivative (poly σ 6 b.left)).eval x = a*s^6*p
  secondSlope : 5*(3*x*x-2*(z+w)*x+z*w)*(derivative (poly σ 6 b.right)).eval x +
      (13*(3*x-z-w)+6*a)*s^6*q = 0

structure Exact (b : Record) (σ : ℕ → K) (y u v z w s : K) : Prop where
  den : Form.eval σ (.word b.y) = y
  num : Form.eval σ (.word b.u) = u
  alt : Form.eval σ (.word b.v) = v
  first : Form.eval σ (.word b.z) = z
  second : Form.eval σ (.word b.w) = w
  sign : Form.eval σ (.word b.k) = s
  power : Form.eval σ (.word b.k₆) = s^6

@[simp] theorem Form.value0 : Form.eval σ 0 = (0:K) := by
  change ((((0:ℕ):ℤ)):K) = _
  simp

@[simp] theorem Form.value1 : Form.eval σ 1 = (1:K) := by
  change ((((1:ℕ):ℤ)):K) = _
  simp

@[simp] theorem Form.value2 : Form.eval σ 2 = (2:K) := by
  change ((((2:ℕ):ℤ)):K) = _
  simp

@[simp] theorem Form.value3 : Form.eval σ 3 = (3:K) := by
  change ((((3:ℕ):ℤ)):K) = _
  simp

@[simp] theorem Form.value5 : Form.eval σ 5 = (5:K) := by
  change ((((5:ℕ):ℤ)):K) = _
  simp

@[simp] theorem Form.value6 : Form.eval σ 6 = (6:K) := by
  change ((((6:ℕ):ℤ)):K) = _
  simp

@[simp] theorem Form.value12 : Form.eval σ 12 = (12:K) := by
  change ((((12:ℕ):ℤ)):K) = _
  simp

@[simp] theorem Form.value13 : Form.eval σ 13 = (13:K) := by
  change ((((13:ℕ):ℤ)):K) = _
  simp

variable [CharP K 19]

theorem Parameters.exact (g : Parameters t y u v z w s)
    (h : b.parameters = true) (r : ℕ → K) : Exact b (assign t r) y u v z w s := by
  simp only [Record.parameters,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h₀,h₁⟩,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩ := h
  have ok := @Form.checked K _ _ (assign t r)
  have e₀ := ok h₀
  have e₁ := ok h₁
  have e₂ := ok h₂
  have e₃ := ok h₃
  have e₄ := ok h₄
  have e₅ := ok h₅
  have e₆ := ok h₆
  simp only [Form.eval_sub,Form.eval_add,Form.eval_mul,Form.value1,Form.value2,Form.value6,Form.value12,parameter,
    Form.eval_power,sub_eq_zero] at e₀ e₁ e₂ e₃ e₄ e₅ e₆
  rw [← g.den] at e₀
  rw [← g.num] at e₁
  rw [← g.alt] at e₂
  rw [e₀,← g.first] at e₃
  rw [e₁] at e₄
  rw [e₀,e₁,e₂,← g.sign] at e₅
  rw [e₅] at e₆
  exact ⟨e₀,e₁,e₂,e₃,(eq_neg_of_add_eq_zero_left e₄).trans g.second.symm,e₅,e₆⟩

theorem Exact.point (e : Exact b σ y u v z w s) {A B D : Form}
    (h : b.point A B D j = true) (hx : Form.eval σ A = x) (hp : Form.eval σ B = p)
    (hq : Form.eval σ D = q) (ha : Form.eval σ (.input j) = a) : At b σ z w s x a p q := by
  simp only [Record.point,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h₀,h₁⟩,h₂⟩,h₃⟩,h₄⟩ := h
  have e₀ := Form.checked σ h₀
  have e₁ := Form.checked σ h₁
  have e₂ := Form.checked σ h₂
  have e₃ := Form.checked σ h₃
  have e₄ := Form.checked σ h₄
  simp only [Form.eval_sub,Form.eval_add,Form.eval_mul,Form.value2,Form.value3,Form.value5,Form.value6,Form.value13,sample_ok,slope_ok,
    e.first,e.second,e.sign,e.power,hx,hp,hq,ha,sub_eq_zero] at e₀ e₁ e₂ e₃ e₄
  exact ⟨e₀,e₁,e₂,e₃,e₄⟩

theorem Exact.sites (e : Exact b (assign t r) y u v z w s) (h : b.sites j = true) :
    At b (assign t r) z w s z (r 0) (u^3) (j*v*y) ∧
    At b (assign t r) z w s w (r 1) (y^3) (j*v*u) ∧
    At b (assign t r) z w s 0 (r 2) (j*v*(z-w)) (-u*y) := by
  simp only [Record.sites,Bool.and_eq_true] at h
  refine ⟨e.point h.1.1 e.first ?_ ?_ (input t r (by decide)),
    e.point h.1.2 e.second ?_ ?_ (input t r (by decide)),
    e.point h.2 ?_ ?_ ?_ (input t r (by decide))⟩ <;>
    simp [e.den,e.num,e.alt,e.first,e.second]

end Cert

end J2.Eight351
