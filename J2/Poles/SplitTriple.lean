module

public import J2.Poles.NextDiagonal

/-! # Horizontal bounds after a two-to-one split on the diagonal -/

@[expose] public section
noncomputable section
namespace J2.Poles.OuterOrders
open Polynomial

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q : Plane K} {m E F n : ℕ} {J : K} (h : OuterOrders P m E) (hm : m = 3*E)
include h hm

theorem cap_small (hp : Level (dir 1 1) P m)
    (hk : (faceCol (dir 1 1) m P).rootMultiplicity 0 = E) : Bound (axis 0) P (↑(2*E:ℕ)) := by
  by_contra hn
  obtain ⟨v,L,hy,hx,hl,ht,hd,ho⟩ := next_diagonal h.vertex hp hk (by omega) hn
  have he := h.ep
  have hL : v 0*E < L := by
    rw [hl,Nat.cast_mul,Nat.cast_ofNat]
    have he' := Int.natCast_pos.mpr he
    have h₁ := mul_pos (hy.trans hx) he'
    have h₂ := mul_pos hy he'
    linear_combination h₁ + h₂
  have hg := faceCol_gaps hy hx L P
  obtain ⟨a,_,ha,hu⟩ := hg.order_at_zero (ht.faceCol_ne (by omega)) (by omega)
  have := Nat.le_of_dvd ha (h.orders hy (by omega) hL ht a)
  omega

/-- At the larger diagonal root the only candidate before the horizontal
bound has slope 1/2. Its two equal orders contradict the negative clock. -/
theorem cap_large (hp : Level (dir 1 1) P m)
    (hk : (faceCol (dir 1 1) m P).rootMultiplicity 0 = 2*E)
    (hj : localJac E F P Q = MvPolynomial.C J*x K^n) (hn : J ≠ 0)
    (hc : n+2 = E+F) : Bound (axis 0) P E := by
  by_contra hu
  obtain ⟨v,L,hy,hx,hl,ht,hd,ho⟩ := next_diagonal h.vertex hp hk (by omega) hu
  have he := h.ep
  have hL : v 0*E < L := by
    rw [hl]
    exact lt_add_of_pos_right _ (mul_pos hy (by positivity))
  have hf := ht.faceCol_ne (by omega)
  have hg := faceCol_gaps hy hx L P
  obtain ⟨a,_,ha,hu⟩ := hg.order_at_zero hf (by omega)
  have ha' := Nat.le_of_dvd ha (h.orders hy (by omega) hL ht a)
  have hv : v 0 = 2*v 1 := by
    by_contra hh
    have hg' : Gaps 3 (faceCol v L P) := by
      rcases lt_or_gt_of_ne hh with hv|hv
      · exact between (p := 1) hy (by simpa) (by simpa) le_rfl
      exact separated (p := 2) hy (by simpa)
    obtain ⟨t,_,ht',hv⟩ := hg'.order_at_zero hf (by omega)
    have := Nat.le_of_dvd ht' (h.orders hy (by omega) hL ht t)
    omega
  obtain ⟨z,hz,hdiv⟩ := outer_face_pole hj hn hc (by omega) (by norm_num; omega) hL ht
    (by omega) (by
      intro z heq
      by_cases hz : z = 0
      · subst z; omega
      have := hg.order_bound hz
      omega)
  have hz' : z ≠ 0 := by intro hz'; subst z; omega
  have hl' := Nat.le_of_dvd hz (h.orders hy (by omega) hL ht z)
  have heq : (faceCol v L P).rootMultiplicity z = E := by
    have := hg.order_bound hz'
    omega
  have hh : (2:ℤ)*(v 1*E) ∣ 3*(v 1*E) := by
    rw [heq,hl,hv] at hdiv
    push_cast at hdiv
    convert hdiv using 1 <;> ring
  exact absurd ((mul_dvd_mul_iff_right (mul_pos hy (Int.natCast_pos.mpr he)).ne').mp hh)
    (by decide)

end J2.Poles.OuterOrders
