module

public import J2.Opposite.Start

/-! # The first genuine opposite edge lies strictly past the diagonal -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.Opposite

variable {K : Type*} [Field K] {P Q H : Plane K} {α : K}
  {r s A B g p k w : ℕ}

theorem row_degree {t : ℤ} (hh : IsWeightedHomogeneous (mixed p k) H t)
    (ht : Top (axis 0) H B) (hp : 0 < p) : (row H).natDegree = B := by
  have hx := profile_top hh (by decide : (0:Fin 2) ≠ 1)
    (by rw [mixed_one]; omega) ht.nonzero
  rw [profile_zero] at hx
  exact Nat.cast_injective (hx.unique ht)

theorem base_gap (h : Rising P r B A p k)
    (hh : IsWeightedHomogeneous (mixed p k) H ((p:ℤ)*A-k*B)) (ht : Top (axis 1) H A)
    (hx : Top (axis 0) H B) (ha : α ≠ 0)
    (he : face (mixed p k) (r*((p:ℤ)*A-k*B)) P = C α*H^r) :
    (row H).rootMultiplicity 0 < B := by
  have hp := h.up
  have hl := profile_bottom hh (by decide : (0:Fin 2) ≠ 1)
    (by rw [mixed_one]; omega) hx.nonzero
  rw [profile_zero,← row_order_zero] at hl
  by_contra! hn
  have hm := mixed_narrow h.up h.vp hh ht (hl.bound.mono (by omega))
  apply h.wide.not_mono (i := r*B) (j := r*A)
  rw [he]
  exact (hm.pow r).C_mul ha

variable [CharZero K]

theorem weight (h : Rising P r B A p k) (hk : MinBad P Q)
    (hd : DegreeData P.totalDegree Q.totalDegree g r s) :
    ∃ w : ℕ, p ≤ w ∧ (w:ℤ) = (p:ℤ)*A-k*B := by
  have hl := hk.mixed_lower hd h.up h.top.bound
  have hpos := h.up.trans_le hl
  exact ⟨_,by omega,Int.toNat_of_nonneg hpos.le⟩

variable [IsAlgClosed K]

theorem slope (h : Rising P r B A p k) (hk : MinBad P Q)
    (hd : DegreeData P.totalDegree Q.totalDegree g r s) (hab : B < A)
    (hc : p.Coprime k) : p < k := by
  obtain ⟨w,hpw,hw⟩ := weight h hk hd
  have hp : 0 < p := by exact_mod_cast h.up
  have hkp : 0 < k := by exact_mod_cast h.vp
  have hpos := Nat.mul_pos hd.left_pos (hp.trans_le hpw)
  have ht := h.top
  have hwid := h.wide
  have hx := h.height
  rw [← hw,← Nat.cast_mul] at ht hwid hx
  rcases lt_trichotomy p k with hlt|he|hgt
  · exact hlt
  · subst k
    obtain rfl := (Nat.coprime_self p).mp hc
    exact (hk.keller.no_diagonal ht (Nat.cast_pos.mpr hpos) hwid).elim
  have hh := homogeneous_face (mixed p k) (↑(r*w:ℕ)) P
  have hw' : (↑(r*w:ℕ):ℤ) = (p:ℤ)*(r*A:ℕ)-k*(r*B:ℕ) := by
    rw [mixed_scaled,Nat.cast_mul,hw]
  have hdg := row_degree hh (B := r*B) (by
    apply mixed_extreme_x h.up h.vp _ hx
    rw [← hw']; exact hh) hp
  obtain ⟨L,hl,hj⟩ := hk.keller.aux ht (Nat.cast_pos.mpr hpos)
    (by rw [mixed_zero,mixed_one]; omega)
  have heq := mixed_clock hp hgt hpos hh ht.ne hl hj
  have hy : 0 < mixed p k 1 := by rw [mixed_one]; omega
  have hr := hwid.row_positive hh hy
  have hL : 1 < (row L).natDegree := by
    by_contra! hle
    obtain ⟨z,hz⟩ := heq.linear_root hr hle
    exact hwid.no_full_row hh h.vp (by omega) z hz
  have he₁ := heq.degree hr hL
  rw [hdg] at he₁
  have he₂ := Nat.le_mul_of_pos_right (r*w) (by omega : 0 < (row L).natDegree)
  have h₁ := Nat.mul_lt_mul_of_pos_left hab hd.left_pos
  have h₂ : (↑(r*w:ℕ):ℤ) ≤ (↑((p-k)*(r*B):ℕ):ℤ) := by exact_mod_cast he₂.trans_eq he₁.symm
  rw [hw',Nat.cast_mul (p-k),Nat.cast_sub hgt.le,sub_mul] at h₂
  have := mul_lt_mul_of_pos_left (show (↑(r*B:ℕ):ℤ) < (↑(r*A:ℕ):ℤ) by omega)
    (show 0 < (p:ℤ) by omega)
  omega

end J2.Opposite
