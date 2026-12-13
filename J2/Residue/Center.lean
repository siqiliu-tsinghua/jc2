module

public import J2.Residue.Piece

/-! # Moving a chosen pole to the origin -/

@[expose] public section
noncomputable section
namespace J2.Residue

variable {K : Type*} [Field K] {P Q B V R S : Plane K} {k l m N i : ℕ} {z : K}

open Polynomial in
theorem eval_unit {b v : Polynomial K} (hc : IsCoprime b v) (hz : b.eval z = 0) :
    v.eval z ≠ 0 := by
  obtain ⟨a,c,he⟩ := hc
  intro h
  have ht := congrArg (eval z) he
  simp [hz,h] at ht

open Polynomial in
theorem Piece.order (h : Piece P Q B R k N) (hk : 0 < k)
    (hb : border B = (X-C z)^k) (hn : 0 < N) :
    (border P).rootMultiplicity z = k := by
  classical
  obtain ⟨V,_,Z,_,hc,hp,_⟩ := h.data
  have hv := eval_unit (z := z) hc (by simp [hb,hk.ne'])
  have hv' : border V ≠ 0 := fun he => hv (by rw [he,eval_zero])
  rw [hp,map_add,map_mul,map_mul,map_pow,border_x,zero_pow hn.ne',zero_mul,add_zero,
    rootMultiplicity_mul (mul_ne_zero h.monic.border_ne hv'),rootMultiplicity_eq_zero hv,
    add_zero,hb,order_pow (X_sub_C_ne_zero _),rootMultiplicity_X_sub_C,ite_eq_left rfl,mul_one]

def center (z : K) := subst (x K) (y K + MvPolynomial.C z)

theorem shift_bound {a : ℤ} (h : Bound (axis 1) P a) (z : K) :
    Bound (axis 1) (center z P) a :=
  h.subst (bound_x _ _) (bound_center (by decide) _)

theorem shift_slice (h : Bound (axis 1) P m) (z : K) :
    slice (center z P) m = slice P m := by
  simpa [center,moveY] using h.slice_moveY (-Polynomial.C z)

theorem border_center (P : Plane K) (z : K) :
    border (center z P) = (border P).comp (Polynomial.X+Polynomial.C z) := by
  rw [center,border_subst,map_add,border_y,border_C]

theorem Piece.shift (h : Piece P Q B R k N) (z : K) :
    Piece (center z P) (center z Q) (center z B) (center z R) k N := by
  obtain ⟨V,H,Z,T,hc,hp,hq⟩ := h.data
  refine ⟨⟨shift_bound h.monic.bound _,(shift_slice h.monic.bound z).trans h.monic.top⟩,
    shift_bound h.low _,center z V,center z H,center z Z,center z T,?_,?_,?_⟩
  · rw [border_center,border_center]
    exact hc.map (Polynomial.compRingHom _)
  · simp [hp,center]
  · simp [hq,center]

theorem shift_entry (h : Low P m) (hm : 0 < m) (z : K) (i : ℕ) :
    entry (center z P) i (m-1) = entry P i (m-1) := by
  have hb : Bound (axis 1) P (↑(m-1:ℕ)) := by rw [Nat.cast_sub hm,Nat.cast_one]; exact h
  rw [← slice_coeff,shift_slice hb,slice_coeff]

theorem Piece.local_pole [IsAlgClosed K] (h : Piece P Q B R m N) (hm : 0 < m)
    (hi : i < N) (hr : entry R i (m-1) ≠ 0) :
    ∃ (z : K) (k : ℕ) (U W : Plane K), 0 < k ∧ k ≤ m ∧ (border B).rootMultiplicity z = k ∧ (border P).rootMultiplicity z = k ∧
      Piece (center z P) (center z Q) U W k N ∧ border U = Polynomial.X^k ∧
      entry W i (k-1) ≠ 0 := by
  obtain ⟨z,k,U,W,hk,hl,hkB,hw,hu,he⟩ := h.pick hm hi hr
  refine ⟨z,k,_,_,hk,hl,hkB,hw.order hk hu (by omega),hw.shift z,?_,?_⟩
  · rw [border_center,hu,Polynomial.pow_comp,Polynomial.sub_comp,Polynomial.X_comp,
      Polynomial.C_comp,add_sub_cancel_right]
  · rw [shift_entry hw.low hk]
    exact he

theorem Piece.pole [IsAlgClosed K] (h : Piece P Q B R m N) (hm : 0 < m)
    (hi : i < N) (hr : entry R i (m-1) ≠ 0) :
    ∃ (z : K) (k : ℕ) (U W : Plane K), 0 < k ∧ k ≤ m ∧ (border P).rootMultiplicity z = k ∧
      Piece (center z P) (center z Q) U W k N ∧ border U = Polynomial.X^k ∧
      entry W i (k-1) ≠ 0 := by
  obtain ⟨z,k,U,W,hk,hl,_,ht⟩ := h.local_pole hm hi hr
  exact ⟨z,k,U,W,hk,hl,ht⟩

theorem Piece.at_zero (h : Piece P Q B R k N) (hb : border B = Polynomial.X^k)
    (hk : 0 < k) :
    ∃ V H Z T : Plane K, (border V).eval 0 ≠ 0 ∧
      P = B*V+x K^N*Z ∧ Q = R*V+H*B+x K^N*T := by
  obtain ⟨V,H,Z,T,hc,hp,hq⟩ := h.data
  exact ⟨V,H,Z,T,eval_unit hc (by simp [hb,hk.ne']),hp,hq⟩

end J2.Residue
