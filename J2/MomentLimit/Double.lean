module

public import J2.Moment.Paired

/-! # The equality case of the doubled moment bound -/

@[expose] public section
noncomputable section
namespace J2.MomentLimit
open Polynomial Residue Moment

variable {K : Type*} [Field K] {P Q B R S T : Plane K}
    {m k l a b E F i N : ℕ} {c : ℤ} {p q : Polynomial K}

theorem smaller {D : ℤ} (hh : D*m = 2*(E:ℤ)) (he : 0 < E)
    (hl : l < m) : D*l < 2*(E:ℤ) := by
  have hpos := pos_of_mul_pos_left (hh.symm ▸ (by omega : 0 < 2*(E:ℤ))) (Int.natCast_nonneg m)
  exact (mul_lt_mul_of_pos_left (Int.ofNat_lt.mpr hl) hpos).trans_eq hh

variable [CharZero K] [IsAlgClosed K]

/-- At equality, the first moment forces a single place unless the
denominator can have a root of exactly half its degree. -/
theorem unique_place (h : Piece P Q B R m N) (g : Piece P (y K*Q) B S m N)
    (hm : 0 < m) (hs : Ratio P Q E F c) (hc : c*m ≤ E) (hi : i+2*E < N)
    (he : 0 < E) (hh : ((E:ℤ)+i-F)*m = 2*E)
    (hn : ∀ z : K, 2*(border P).rootMultiplicity z ≠ m)
    (h₀ : ∀ j ≤ i, entry R j (m-1) = 0) (h₁ : entry S i (m-1) ≠ 0) :
    ∃ z : K, (border P).rootMultiplicity z = m := by
  have hlt (l : ℕ) (_hl : 0 < l) (h : 2*l < m) : ((E:ℤ)+i-F)*l < E := by
    have h' := smaller hh he h
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_left_comm] at h'
    omega
  obtain ⟨z,k,_,_,_,hk,hkm,_,hz,hU,hV,_,hZ,hv⟩ :=
    second_point_of_small h g hm hs hc hi hlt (fun z h => (hn z h).elim) h₀ h₁
  rcases hkm.eq_or_lt with rfl|hlt'
  · exact ⟨z,hz⟩
  exact (hv (second_order hU hV hk (hs.centered z) (less_count hc hkm) hi
    (smaller hh he hlt') hZ)).elim

theorem full_at_cut (h : Piece P Q B R m N) (g : Piece P (y K*Q) B S m N)
    (hm : 0 < m) (hB : border B = X^m) (hs : Ratio P Q E F c)
    (hc : c*m ≤ E) (hi : i+2*E < N) (hh : ((E:ℤ)+i-F)*m = 2*E)
    (h₀ : ∀ j ≤ i, entry R j (m-1) = 0) (h₁ : entry S i (m-1) ≠ 0)
    (ha : 0 < a) (hb : 0 < b) (hl : a*m < b*E)
    (hw : Bound (inward a b) P (-((a:ℤ)*m)))
    (hn : ∀ z : K, 2*(col (front P m a b)).rootMultiplicity z ≠ m) :
    ∃ z : K, (col (front P m a b)).rootMultiplicity z = m := by
  have hp := h.starts hm hB (by omega)
  obtain ⟨j,n,T,hj,hN,hN',hT,hv⟩ := zoom_linear g hm hB hi h₁ ha hb hl.le hw
  have hu := h.zoom hm hB ha hb hw (show a*m+n ≤ b*N by omega)
  have hh' : ((↑(b*E-a*m:ℕ):ℤ)+↑j-↑(b*F:ℕ))*m = 2*↑(b*E-a*m:ℕ) := by
    have he : (j:ℤ) = ↑(b*i+a*(m-1):ℕ)-a := eq_sub_of_add_eq (by exact_mod_cast hj.symm)
    rw [he,Nat.cast_sub hl.le,Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_mul,
      Nat.cast_mul,Nat.cast_sub hm,Nat.cast_one,Nat.cast_mul]
    linear_combination (b:ℤ)*hh
  rw [← show border (reindex (inward a b) (-((a:ℤ)*m)) 1 P) = col (front P m a b)
    from hw.border_reindex 1] at hn ⊢
  exact unique_place hu hT hm (hs.change hp hm hc hl.le hw) (shift_excess hc hl.le)
    hN' (Nat.sub_pos_of_lt hl) hh' hn (zoom_zeroes hb hj.symm h₀) hv

end J2.MomentLimit
