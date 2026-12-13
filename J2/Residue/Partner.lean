module

public import J2.Residue.Two
public import J2.Local.Layer

/-! # Transferring a total degree bound when one radial degree is zero -/

@[expose] public section
noncomputable section
namespace J2.Residue
open MvPolynomial

variable {K : Type*} [Field K] [CharZero K] {P Q : Plane K} {m n : ℕ} {c : ℤ}

theorem Source.partner_level (h : Source P Q m n c) (hp : Level (dir 1 1) P m)
    (hm : 0 < m) (ht : idx 0 m ∈ P.support) (hc : 1 ≤ c) :
    Level (dir 1 1) Q n := by
  by_cases hq : Q = 0
  · rw [hq]; exact bound_zero _ _
  have hw : dir 1 1 = inward (-1) (-1) := by funext i; fin_cases i <;> rfl
  unfold Level at hp ⊢
  rw [dir_one,mul_one,hw] at hp ⊢
  have he : wt (inward (-1) (-1)) (idx 0 m) = m := by simp [wt_inward]
  have hP := layer_of_top (top_of_mem hp ht he) (m:ℤ)
  rw [neg_one_mul,neg_add_cancel] at hP
  obtain ⟨B,g,hQ⟩ := layer_exists (-1) (-1) n hq
  by_cases hb : B ≤ 0
  · exact hQ.top.bound.mono (by omega)
  have hh := hP.bracket hQ
  obtain ⟨J,hj⟩ := h
  have hu := ((bound_x K (inward (-1) (-1))).pow ((m:ℤ)+n-c).toNat).C_mul J
  rw [inward_zero] at hu
  have hz : face (inward (-1) (-1)) (0+B+(-1)-(-1)*((m:ℤ)+n)) (C J*x K^((m:ℤ)+n-c).toNat)
      = 0 := hu.face_zero (by omega)
  rw [hj,hz,map_zero,mul_zero,Int.cast_zero,zero_mul,zero_mul,zero_sub,neg_eq_zero] at hh
  have hg : g ≠ 0 := by
    rw [← hQ.row]
    exact profile_ne (homogeneous_face _ _ _) (by decide : (1:Fin 2) ≠ 0)
      (by rw [inward_zero]; decide) hQ.top.ne
  have hd := (mul_eq_zero.mp hh).resolve_left
    (mul_ne_zero (Int.cast_ne_zero.mpr (by omega : B ≠ 0)) hg)
  have hn := profile_coeff (homogeneous_face (inward (-1) (-1)) (m:ℤ) P)
    (by decide : (1:Fin 2) ≠ 0) (by rw [inward_zero]; decide) he
  rw [idx_right,coeff_face,ite_eq_left he] at hn
  have hs := congrArg (fun f : Polynomial K => f.coeff (m-1)) hd
  rw [Polynomial.coeff_derivative,Polynomial.coeff_zero,Nat.sub_add_cancel hm,hn,← Nat.cast_add_one,Nat.sub_add_cancel hm] at hs
  exact False.elim (mul_ne_zero (mem_support_iff.mp ht) (Nat.cast_ne_zero.mpr hm.ne') hs)

end J2.Residue
