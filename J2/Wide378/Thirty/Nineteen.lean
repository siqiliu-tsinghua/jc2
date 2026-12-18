module

public import J2.Wide378.Thirty.Positive
public import J2.Cover.Recover
public import J2.FiveOrbit.Weight
public import J2.Residue.Linear
public import J2.Residue.ScaleZero

/-! # The nineteenth coefficient from the positive end -/

@[expose] public section
noncomputable section
namespace J2.Wide378.Thirty
open Polynomial Residue Cover Poles Cluster

variable {K : Type*} [Field K] {P Q H U V T R : Plane K}
    {a b z t w J : K} {f g L : K[X]} {m n e k i j l : ℕ}
variable [CharZero K] [IsAlgClosed K]
namespace Frame
variable (h : Frame P Q f a J)
include h

theorem pick (hr : Piece P (T*Q) P R 72 160) (hi : i ≤ 19) :
    Value (center a P) (center a (T*Q)) 60 160 i (entry R i 71) := by
  have he : (border P).rootMultiplicity a = 60 := by
    rw [h.first,order_pow h.monic.ne_zero,h.root]
  apply hr.select_power he (by decide) (by decide) (by omega : i+2*(2*18) < 160)
    (h.source.multiple _)
  intro t ht _
  have hm := Cover.two_orders h.monic.ne_zero ht
  rw [h.root,h.degree] at hm
  rw [h.first,order_pow h.monic.ne_zero]
  have hs : (↑(2*18:ℕ)+i-↑(3*18:ℕ):ℤ) ≤ 1 := by omega
  exact ⟨by omega,lt_of_le_of_lt (mul_le_mul_of_nonneg_right hs (Int.natCast_nonneg _)) (by omega)⟩

theorem ordinary (hr : Table P Q R 72 108 1) (hi : i ≤ 19) :
    Value (center a P) (center a Q) 60 160 i (entry R i 71) := by
  simpa using h.pick (T := 1) (R := R) (by simpa using hr.forward 160) hi

theorem before (hr : Table P Q R 72 108 1) (hi : i ≤ 18) : entry R i 71 = 0 := by
  obtain ⟨H,z,s⟩ := h.resolve
  have t := s.tie
  have hv := h.ordinary hr (by omega : i ≤ 19)
  by_cases hh : i < 16
  · exact hv.early (by decide) t.ap t.bp t.first t.second (by omega) (by decide)
  have hn := hv.next (by decide) t.ap t.bp t.first t.second
    (j := 2*i-31) (M := 160) (by omega) (by decide)
  obtain ⟨α,β,L,hα,hβ,hc⟩ := s.child (h.chart h.root (by decide))
  exact (mul_eq_zero.mp (hc.before (by omega : 2*i-31 ≤ 5) (hn.scale hα β))).resolve_left
    (div_ne_zero hβ hα)

theorem pulse (hr : Table P Q R 72 108 1) (hs : Table P (y K*Q) T 72 109 1)
    (hz : entry R 19 71 = 0) : entry T 19 71 ≠ 0 := by
  intro hv
  obtain ⟨H,z,s⟩ := h.resolve
  have t := s.tie
  have h₀ := h.ordinary hr (le_refl 19)
  have h₁ := h.pick (hs.forward 160) (le_refl 19)
  rw [hz] at h₀
  rw [hv] at h₁
  have h₂ : Value (center a P) (y K*center a Q) 60 160 19 0 := by
    have hh := h₁.add (h₀.pad (-a) 0)
    rwa [map_mul,show center a (y K) = y K+MvPolynomial.C a by simp [center],
      pow_zero,one_mul,map_neg,neg_mul,add_mul,add_neg_cancel_right,mul_zero,zero_add] at hh
  have h₃ := t.second.ypow_mul 1 1
  rw [pow_one,pow_one] at h₃
  have hn := h₂.next (by decide) t.ap t.bp t.first h₃
    (j := 6) (M := 160) rfl (by decide)
  have he := t.second.focus_ypow_mul 1 1
  simp only [pow_one] at he
  change AtIndex (focus 1 2 60 (center a P)) (focus 1 2 91 (y K*center a Q)) 60 160 6 0 at hn
  rw [he] at hn
  obtain ⟨α,β,L,hα,_,hc⟩ := s.child (h.chart h.root (by decide))
  apply hc.pulse ((t.first.focus_character t.bp (by decide) (by decide)).scale _)
    ((t.second.focus_character t.bp (by decide) (by decide)).scale _)
  rw [mul_left_comm]
  exact hn.scale_zero hα β

end Frame

end J2.Wide378.Thirty
