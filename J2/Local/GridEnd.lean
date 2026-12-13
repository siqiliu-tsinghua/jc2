module

public import J2.Local.Grid
public import J2.Local.Tree

/-!
# The inherited congruence at a terminal slope

The two components keep possibly different shifts of the same lattice.
At least one terminal face must meet the horizontal axis. The gap from
that term to its old vertex is restricted by the full inherited lattice.
-/

@[expose] public section
namespace J2

namespace Sieve

def gridEnd (r s D c A B k : ℕ) : Bool :=
  let m := (r+s)*k-1
  let n := (r+s)*D-c
  terminal r s D c k &&
    (decide (B*m ∣ (n+m*A)*(r*k)) || decide (B*m ∣ (n+m*A)*(s*k)))

end Sieve

variable {K : Type*} [Field K] {P Q U V : Plane K}
  {r s D c A B k l a b d e n m : ℕ} {t u : ℤ}

theorem Shifts.grid_both [CharZero K] (path : Shifts r s c k P Q U V) (h : Chart P Q r s D c k)
    (hp : Grid P A B t) (hq : Grid Q A B u) : Grid U A B t ∧ Grid V A B u := by
  suffices Chart U V r s D c k ∧ Grid U A B t ∧ Grid V A B u from this.2
  induction path with
  | refl => exact ⟨h,hp,hq⟩
  | push _ tie _ split hz ih =>
    have hd := ih.2.1.pure split hz h.rp h.kp ih.1.first.mem
    exact ⟨ih.1.move tie.ap _,ih.2.1.shift hd _,ih.2.2.shift hd _⟩

theorem Grid.need (hp : Grid P A B t) (h : Starts P l)
    (hb : 0 < b) (he : b*n = a*m) (hno : ¬B*m ∣ (n+m*A)*l) :
    Bound (-axis 1) (front P l a b) (-1) := by
  intro v hv
  rw [wt_neg,wt_axis]
  by_contra! hlt
  have hy : v 1 = 0 := by omega
  have hx := inward_term hv
  rw [hy,mul_zero,add_zero] at hx
  have hl : B ∣ v 0 + A*l := by
    obtain ⟨x,hd⟩ := hp v (mem_face_iff.mp hv).1
    obtain ⟨y,hf⟩ := hp _ h.mem
    rw [idx_left,idx_right,Nat.cast_zero] at hf
    rw [hy,Nat.cast_zero] at hd
    apply Int.natCast_dvd_natCast.mp
    push_cast
    exact ⟨x-y,by linear_combination hd-hf⟩
  have hh : n*l = m*v 0 := by
    apply Nat.mul_left_cancel hb
    rw [← mul_assoc,he,mul_left_comm b,hx]; ring
  apply hno
  rw [add_mul,hh,mul_assoc,← mul_add,mul_comm B]
  exact mul_dvd_mul_left m hl

theorem Chart.gridEnd (h : Chart P Q r s D c k) (t' : Tie P Q r s k a b)
    (u' : Cut r s D c k a b d e) (he : e = (r+s)*d)
    (hp : Grid P A B t) (hq : Grid Q A B u) : Sieve.gridEnd r s D c A B k = true := by
  have hk := Nat.mul_pos (Nat.add_pos_left h.rp s) h.kp
  have hf := u'.critical_eq he h.bound hk
  simp only [Sieve.gridEnd,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  refine ⟨u'.terminal he (h.critical t' u' he) h.bound hk,?_⟩
  by_contra! hn
  have hP := hp.need h.first u'.bp hf hn.1
  have hQ := hq.need h.second u'.bp hf hn.2
  obtain ⟨J,hJ,hj⟩ := h.front_critical t' u' he
  have hb := hP.localJac hQ (↑(r*D : ℕ)) (↑(s*D : ℕ))
  rw [hj] at hb
  have hfalse := (top_C_X_pow _ hJ _).le hb
  simp [axis] at hfalse

end J2
