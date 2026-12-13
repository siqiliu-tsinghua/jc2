module

public import J2.Poles.Translate
public import J2.Poles.Outer

/-! # Descent to the diagonal when B = D and the residue bound is sharp -/

@[expose] public section
namespace J2.Poles.Data
open Polynomial Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {f : Polynomial K} {J z : K} {r s D c γ i : ℕ}
    (h : Data r s D c D γ P Q R f J)
include h

theorem guide_diagonal (hc : 1 < c) (hz : 0 < f.rootMultiplicity z)
    (hl : f.rootMultiplicity z < D) (hp : Level (dir 1 1) P (r*D)) :
    Level (dir 1 1) Q (s*D) := by
  have hr : 0 < r := Nat.lt_trans (by decide) h.left
  have hm := Nat.mul_pos hr h.dp
  have hn := pow_ne_zero r h.monic.ne_zero
  have ht : Tall P (↑(r*D:ℕ)) c (f^r) := by
    refine ⟨by exact_mod_cast hm,by omega,layer_border h.first hn _,
      not_full_of_order hn (z := z) ?_ ?_,?_⟩
    · rw [order_pow h.monic.ne_zero]; exact Nat.mul_pos hr hz
    · rw [order_pow h.monic.ne_zero,natDegree_pow,h.degree]; exact Nat.mul_lt_mul_of_pos_left hl hr
    · rw [natDegree_pow,h.degree]; exact_mod_cast lt_mul_of_one_lt_left hm hc
  have hq := pow_ne_zero s h.monic.ne_zero
  have hg : Guides P (↑(r*D*1:ℕ)) Q (↑(s*D*1:ℕ)) (↑(s*D*1:ℕ)) := by
    simpa only [mul_one] using
      (ht.outer (layer_border h.second hq (↑(s*D:ℕ))) h.jn
        (by rw [Nat.cast_sub h.bound,add_mul,Nat.cast_add]) h.equation).1
  have hv := h.table.monic.border_top
  rw [border_coeff] at hv
  exact hg.bound_at hm (by decide) (MvPolynomial.mem_support_iff.mpr (hv.trans_ne one_ne_zero))
    (fun he => hq (by rw [← h.second,he,map_zero])) hp

theorem equality_cap (hc : 1 < c) (hγ : 0 < γ) (hz : 0 < f.rootMultiplicity z)
    (hl : f.rootMultiplicity z < D) (hi : r*D+i = s*D+1)
    (hv : entry R i (r*D-1) ≠ 0) :
    ∃ U V W, Data r s D c D γ U V W f J ∧
      Level (dir 1 1) U (r*D) ∧ Level (dir 1 1) V (s*D) := by
  have hm := Nat.mul_pos (Nat.lt_trans (by decide) h.left) h.dp
  let A : Plane K → Plane K → Prop := fun U V => ∃ W, Data r s D c D γ U V W f J
  let G := r*D*(γ-1)
  let H := s*D*(γ-1)
  let d := i*(γ-1)
  have he : r*D+G = r*D*γ := by
    unfold G
    rw [Nat.mul_sub,mul_one]
    exact Nat.add_sub_of_le (Nat.le_mul_of_pos_right _ hγ)
  have hf : s*D+H = s*D*γ := by
    unfold H
    rw [Nat.mul_sub,mul_one]
    exact Nat.add_sub_of_le (Nat.le_mul_of_pos_right _ hγ)
  have hg : ((γ:ℤ)-c)*↑(r*D:ℕ) ≤ G := by
    unfold G
    rw [Nat.cast_mul (r*D) (γ-1),Nat.cast_sub (show 1 ≤ γ from hγ),Nat.cast_one,mul_comm]
    exact mul_le_mul_of_nonneg_left (by omega) (by positivity)
  have hd : i+d+(r*D-1)*γ = s*D*γ := by
    have h₁ := congrArg (fun n => n*γ) hi
    have h₂ := Nat.le_mul_of_pos_right i hγ
    have h₃ := Nat.le_mul_of_pos_left γ hm
    rw [Nat.add_mul,Nat.add_mul,one_mul] at h₁
    unfold d
    rw [Nat.mul_sub,Nat.sub_mul,one_mul,mul_one]
    omega
  have hh : ((G:ℤ)+d-H)*↑(r*D:ℕ) = G := by
    have h₁ : (r:ℤ)*D+i = s*D+1 := by exact_mod_cast hi
    unfold d G H
    push_cast
    linear_combination (r:ℤ)*D*↑(γ-1:ℕ)*h₁
  obtain ⟨U,V,⟨W,g⟩,hp⟩ := h.table.equality_lower hm h.source
    (by have := h.bound; rw [add_mul] at this; omega) he hf hg hv hd hh (l := 1) (mul_one _).symm
    A ⟨R,h⟩ (by
      rintro U V j a hl hu ⟨W,g⟩
      exact ⟨_,g.shear (by omega) hu a⟩)
    hγ le_rfl h.table.first
  exact ⟨U,V,W,g,hp,g.guide_diagonal hc hz hl hp⟩

omit h [CharZero K] [IsAlgClosed K] in
theorem diagonal_test {m n k N : ℕ} {G : Plane K} (hm : MonicY P m) (h₀ : 0 < m)
    (hp : Level (dir 1 1) P m) (hq : Level (dir 1 1) Q n)
    (hg : Bound (dir 1 1) G k) (hi : n+k < i+(m-1)) :
    ∃ W, Piece P (G*Q) P W m N ∧ entry W i (m-1) = 0 := by
  have hq' : Level (dir 1 1) (G*Q) (n+k) := (hg.mul hq).mono (by rw [dir_one]; omega)
  obtain ⟨W,ht⟩ := Residue.table hm h₀ (by decide : 0 < 1) hp hq'
  refine ⟨W,ht.forward N,?_⟩
  by_contra hn
  have hw := ht.numerator _ (MvPolynomial.mem_support_iff.mpr hn)
  rw [wt_idx,dir_one,dir_zero] at hw
  omega

end J2.Poles.Data
