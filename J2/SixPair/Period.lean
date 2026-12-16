module

public import J2.SixPair.Positive
public import J2.Univariate.Orders
public import J2.Local.Corrections

/-! # A light simple root forces the seven-step period through order 28 -/

@[expose] public section
noncomputable section
namespace J2.SixPair
open Polynomial Poles Residue

variable {K : Type*} [Field K] {P Q H T R U V W : Plane K} {f M : K[X]}
  {J a b z u v w : K} {γ i d k : ℕ}
  {S : Plane K} {g : K[X]} {A : ℤ}

def Small (P R : Plane K) := Bound (inward 0 1) (localJac 14 42 P R) (-29)

theorem Small.sub (h : Small P R) (k : Small P S) (a : K) :
    Small P (R - MvPolynomial.C a * S) := by
  rw [Small,localJac_sub,localJac_C_mul]
  exact Bound.sub h (Bound.C_mul k a)

variable [CharZero K]

structure Base (P : Plane K) (f : K[X]) : Prop where
  base : Layer 0 1 14 P 14 (f^2)
  light : ∃ z, f.rootMultiplicity z = 1

omit [CharZero K] in
theorem Frame.base (h : Frame γ P Q R f J) (hz : f.rootMultiplicity 1 = 6)
    [IsAlgClosed K] : Base P f := by
  obtain ⟨S,hs,_,_,ht⟩ := h.lights hz
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  exact ⟨layer_border h.first (pow_ne_zero _ h.monic.ne_zero) _,z,ht z hz⟩

namespace Base
variable (h : Base P f)
include h

theorem period (s : Small P R) (hr : Layer 0 1 42 R A g) (ha : 13 < A) :
    RowRel 14 A (f^2) g ∧ 7 ∣ A := by
  have he := h.base.bracket hr
  rw [Bound.face_zero s (by omega),map_zero,mul_zero,sub_eq_zero] at he
  have ht : RowRel 14 A (f^2) g := he
  obtain ⟨z,hz⟩ := h.light
  have ho : (f^2).rootMultiplicity z = 2 := by
    rw [order_pow (by intro hn; simp [hn] at hz),hz]
  have hd : 0 < (f^2).natDegree := by
    have := order_le_degree (f^2) z
    omega
  have hl := ht.orders (by decide) (h.base.ne (by decide)) (hr.ne (by decide)) hd z
  rw [ho] at hl
  exact ⟨ht,by omega⟩

theorem step (s : Small P R) (hn : 7 ∣ A) (hl : 14 ≤ A)
    (hb : Bound (inward 0 1) R (A-42+6))
    (hs : Layer 0 1 42 S A (f^k)) (ha : k*7 = A) (ht : Small P S) :
    ∃ a : K, Small P (R - MvPolynomial.C a * S) ∧
      Bound (inward 0 1) (R - MvPolynomial.C a * S) (A-42-1) := by
  have hh : Bound (inward 0 1) R (A-42) := by
    by_cases hr : R = 0
    · rw [hr]; exact bound_zero _ _
    obtain ⟨B,g,hg⟩ := layer_exists 0 1 42 hr
    have hu := hg.top.le hb
    apply hg.top.bound.mono
    by_contra! hc
    have := (h.period s hg (by omega)).2
    omega
  by_cases he : face (inward 0 1) (A-42) R = 0
  · refine ⟨0,s.sub ht _,?_⟩
    rw [map_zero,zero_mul,sub_zero]
    exact hh.drop he
  have hr : Layer 0 1 42 R A (faceCol (inward 0 1) (A-42) R) := by
    constructor <;> rw [one_mul]
    · exact ⟨hh,he⟩
    · rfl
  have hm := (h.period s hr (by omega)).1
  have hk : RowRel 14 A (f^2) (f^k) := by
    have h₀ : RowRel 14 7 (f^2) f := by
      simp only [RowRel,derivative_pow]
      push_cast
      rw [map_ofNat]
      ring
    rw [← ha]
    exact h₀.pow k
  obtain ⟨a,hnz,hg⟩ := hm.unique hk (by decide) (h.base.ne (by decide))
    (hr.ne (by decide)) (hs.ne (by decide))
  rw [hg] at hr
  exact ⟨a,s.sub ht _,hr.drop (hs.C_mul hnz) (by decide)⟩

end Base

end J2.SixPair
