module

public import J2.Approx.Power

/-! # Orders of the first error in an arbitrary power approximation -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2
open Residue

variable {K : Type*} [Field K] {P Q U V S T : Plane K} {m a b q k r s c l n : ℕ}
  {f : Polynomial K} {z : K}

theorem starts_pow (hp : Starts P (n*m)) (he : P-S^n = x K^q*T) (hq : 0 < q) (hn : 0 < n) :
    Starts S m := by
  have hh := congrArg border he
  rw [map_sub,map_pow,map_mul,map_pow,border_x,zero_pow hq.ne',zero_mul,sub_eq_zero] at hh
  have hs : border S ≠ 0 := fun h => hp.ne (by rw [hh,h,zero_pow hn.ne'])
  have ht := hp.ord
  rw [hh,trailing_pow _ hs] at ht
  exact ⟨hs,Nat.mul_left_cancel hn ht⟩

structure PowerRow (n : ℕ) (P : Plane K) (q : ℕ) (f : Polynomial K) : Prop where
  pos : 0 < q
  nz : f ≠ 0
  repr : ∃ S T : Plane K, P-S^n = x K^q*T ∧ border T = f

namespace PowerRow

theorem shift (h : PowerRow n P q f) (ha : 0 < a) (z : K) :
    PowerRow n (subst (x K) (shiftY a z) P) q f := by
  obtain ⟨S,T,he,ht⟩ := h.repr
  exact ⟨h.pos,h.nz,subst (x K) (shiftY a z) S,subst (x K) (shiftY a z) T,
    by rw [← map_pow,← map_sub,he,map_mul,map_pow,subst_x],(border_shear _ ha z).trans ht⟩

theorem shifts (h : PowerRow n P q f) (path : Shifts r s c k P Q U V) :
    PowerRow n U q f := by
  induction path with
  | refl => exact h
  | push _ t _ _ _ ih => exact ih.shift t.ap _

theorem at_center (h : PowerRow n P q f) (z : K) :
    PowerRow n (center z P) q (f.comp (Polynomial.X+Polynomial.C z)) := by
  obtain ⟨S,T,he,ht⟩ := h.repr
  exact ⟨h.pos,mt Polynomial.comp_X_add_C_eq_zero_iff.mp h.nz,center z S,center z T,
    by rw [← map_pow,← map_sub,he,map_mul,map_pow,center,subst_x],by rw [border_center,ht]⟩

variable [CharZero K] [IsAlgClosed K]

theorem weight (h : PowerRow n P q f) (hn : 1 < n) (hm : 0 < m) (hp : Starts P (n*m))
    (hb : Bound (inward a b) P (-((a:ℤ)*↑(n*m:ℕ)))) (ht : a*m ≤ b*q) :
    a*(n*m) ≤ b*q+a*f.natTrailingDegree := by
  obtain ⟨S,T,he,hd⟩ := h.repr
  have hh := ((starts_pow hp he h.pos (by omega)).power_bound hp hm hn hb ⟨T,he⟩ ht h.pos).pow n
  rw [show (n:ℤ)*-((a:ℤ)*m) = -((a:ℤ)*↑(n*m:ℕ)) by push_cast; ring] at hh
  have hu := hb.sub hh
  rw [he] at hu
  rw [← hd]
  exact Bound.order_row hu (hd.trans_ne h.nz)

theorem initial_order (h : PowerRow n P q f) (hn : 1 < n) (hm : 0 < m)
    (hp : Starts P (n*m)) (hb : Bound (inward a b) P (-((a:ℤ)*↑(n*m:ℕ)))) (hb' : 0 < b) :
    (n-1)*m ≤ f.natTrailingDegree ∨ a*(n*m) ≤ b*q+a*f.natTrailingDegree := by
  rcases le_total (a*m) (b*q) with hle|hle
  · exact .inr (h.weight hn hm hp hb hle)
  have hw := h.weight hn hm hp (weaken (u := q) (v := m) hb hb' (by
    rw [mul_comm q,mul_comm m]; exact hle)) (mul_comm _ _).le
  rw [show n*m = (n-1)*m+m by rw [← Nat.succ_mul,show (n-1).succ = n by omega],
    mul_add,mul_comm m q] at hw
  exact .inl (Nat.le_of_mul_le_mul_left (by omega) h.pos)

theorem order (h : PowerRow n P q f) (hn : 1 < n) (hm : 0 < m)
    (path : Shifts r s c l (center z P) Q U V) (hp : Starts U (n*m))
    (hb : Bound (inward a b) U (-((a:ℤ)*↑(n*m:ℕ)))) (hb' : 0 < b) :
    (n-1)*m ≤ f.rootMultiplicity z ∨ a*(n*m) ≤ b*q+a*f.rootMultiplicity z := by
  rw [Polynomial.rootMultiplicity_eq_natTrailingDegree]
  have h' := (h.at_center z).shifts path
  exact h'.initial_order hn hm hp hb hb'

end PowerRow
end J2
