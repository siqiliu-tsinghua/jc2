module

public import J2.Cusp.Primitive

/-! # A short nonconstant remainder excludes quadratic dependence -/

@[expose] public section
noncomputable section
namespace J2.Cusp
open Polynomial

variable {K : Type*} [Field K] {P Q : Plane K} {p q f g A B G : K[X]}
  {m n i j k d b w : ℕ} {J z a c : K}
variable {R : K[X]}

structure Short (p q : K[X]) (b : ℕ) : Prop where
  size : 2 ≤ b
  left : p.natDegree = 2*b
  right : q.natDegree = 3*b
  tail : ∃ a : K, ∃ R, q^2-p^3 = C a*p+R ∧ 0 < R.natDegree ∧ R.natDegree < 2*b

theorem affine (h₁ : 0 < R.natDegree) (h₂ : R.natDegree < p.natDegree)
    (he : C a*p+R = C c) : False := by
  by_cases ha : a = 0
  · rw [ha,map_zero,zero_mul,zero_add] at he
    rw [he,natDegree_C] at h₁
    omega
  have hh := natDegree_add_eq_left_of_natDegree_lt
    (show R.natDegree < (C a*p).natDegree by rwa [natDegree_C_mul ha])
  rw [he,natDegree_C,natDegree_C_mul ha] at hh
  omega

theorem Short.difference (h : Short p q b) :
    q^2-p^3 ≠ 0 ∧ (q^2-p^3).natDegree ≤ 2*b := by
  obtain ⟨a,R,he,h₁,h₂⟩ := h.tail
  rw [he]
  refine ⟨fun hz => affine h₁ (h₂.trans_eq h.left.symm) (a := a) (c := 0) (by rwa [map_zero]),?_⟩
  have ht := natDegree_mul_le (p := C a) (q := p)
  rw [natDegree_C,h.left] at ht
  exact (natDegree_add_le _ _).trans (max_le (by omega) h₂.le)

variable [CharZero K]

theorem Short.unique (h : Short p q b) (hf : (f^2-p^3).natDegree ≤ 2*b) : q^2 = f^2 := by
  have hd := h.difference.2
  have ht := (natDegree_sub_le (q^2-p^3) (f^2-p^3)).trans (max_le hd hf)
  rw [sub_sub_sub_cancel_right,show q^2-f^2 = (q-f)*(q+f) by ring] at ht
  by_contra hn
  have h₀ : (q-f)*(q+f) ≠ 0 := by rw [show (q-f)*(q+f) = q^2-f^2 by ring]; exact sub_ne_zero.mpr hn
  rw [natDegree_mul (left_ne_zero_of_mul h₀) (right_ne_zero_of_mul h₀)] at ht
  have h₁ := natDegree_add_le (q-f) (q+f)
  rw [show q-f+(q+f) = C 2*q by rw [map_ofNat]; ring,
    natDegree_C_mul (two_ne_zero' K),h.right] at h₁
  have := h.size
  omega

theorem Short.no_square (h : Short p q b) (he : p = f^2+C c) : False := by
  let t := c/2
  have h₂t : c = 2*t := by unfold t; ring
  let T := f^3+C (3*t)*f
  have ht : T^2-p^3 = C (-(3*t^2))*p+C (-(2*t^3)) := by
    unfold T
    rw [he,h₂t]
    simp only [map_mul,map_neg,map_pow,map_ofNat]
    ring
  have hd : (T^2-p^3).natDegree ≤ 2*b := by
    rw [ht]
    apply (natDegree_add_le _ _).trans
    have hu := natDegree_mul_le (p := C (-(3*t^2))) (q := p)
    rw [natDegree_C,h.left] at hu
    rw [natDegree_C]
    omega
  obtain ⟨a,R,hr,h₁,h₂⟩ := h.tail
  rw [h.unique hd,ht] at hr
  exact affine h₁ (h₂.trans_eq h.left.symm) (a := a-(-(3*t^2))) (c := -(2*t^3))
    (by rw [map_sub]; linear_combination -hr)

theorem Short.not_quadratic [IsAlgClosed K] (h : Short p q b)
    (he : p = C a*A^2+C c) : False := by
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq a (by decide : 0 < 2)
  exact h.no_square (f := C u*A) (c := c) (by rw [he,mul_pow,← map_pow,hu])

end J2.Cusp
