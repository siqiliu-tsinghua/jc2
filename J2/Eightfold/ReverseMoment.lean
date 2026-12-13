module

public import J2.Eightfold.Support
public import J2.Residue.DivideDir
public import J2.Residue.Mirror

/-!
# The weighted residue at the opposite poles

On the quadratic cover the two poles have the same contribution at odd
order. The extra factor kills that contribution at order nine.
-/

@[expose] public section
noncomputable section
namespace J2.Eightfold
open MvPolynomial Residue

variable {K : Type*} [Field K] {P Q R B W : Plane K} {f : Polynomial K} {J z : K}

def weight (z : K) : Plane K := (y K^2-C (z^2)*x K)^3

theorem weight_hom (z : K) : IsWeightedHomogeneous (dir 2 1) (weight z) 6 := by
  have hx := (isWeightedHomogeneous_X K (dir 2 1) 0).C_mul (z^2)
  have hy := (isWeightedHomogeneous_X K (dir 2 1) 1).pow 2
  norm_num at hx hy
  have hh := (hy.sub hx).pow 3
  norm_num at hh
  unfold weight; rw [map_pow]; exact hh

theorem weight_rev (z : K) :
    reindex (dir 2 1) 6 1 (weight z) = (y K^2-C (z^2))^3 := by
  rw [reindex_hom (weight_hom z)]
  simp [weight]

theorem fixed {n : ℕ} (hn : Even n) (h : Bound (dir 2 1) P n) :
    mirror (reindex (dir 2 1) n 1 P) = reindex (dir 2 1) n 1 P := by
  ext d
  rw [← idx_eta d]
  change entry (mirror _) _ _ = entry _ _ _
  rw [mirror_entry]
  by_cases he : entry (reindex (dir 2 1) n 1 P) (d 0) (d 1) = 0
  · rw [he,mul_zero]
  unfold entry at he
  rw [idx_eta] at he
  obtain ⟨v,hv,rfl⟩ := reindex_hit (mem_support_iff.mpr he)
  have hh := h _ hv
  rw [wt_dir] at hh
  obtain ⟨t,rfl⟩ := hn
  have ht : Even ((↑(t+t:ℕ)-wt (dir 2 1) v).toNat+v 1) := by
    refine ⟨t-v 0,?_⟩
    rw [wt_dir]; omega
  rw [idx_left,idx_right,ht.neg_one_pow,one_mul]

variable [CharZero K]

theorem cancel_pole
    (hw : Piece P ((y K^2-C (z^2))^3*Q) B W 12 34)
    (hb : border B = (Polynomial.X-Polynomial.C z)^12)
    (hp : Bound (inward 1 1) (center z P) (-12)) (hs : Source P Q 12 18 (-3)) :
    entry W 9 11 = 0 := by
  have hh : border (center z B) = Polynomial.X^12 := by
    rw [border_center,hb,Polynomial.pow_comp,Polynomial.sub_comp,Polynomial.X_comp,
      Polynomial.C_comp,add_sub_cancel_right]
  have hu := (hw.shift z).zoom (by decide) hh (by decide : 0 < 1) (by decide : 0 < 1)
    hp (by decide : 1*12+21 ≤ 1*34)
  have h₁ := (hs.centered z).change (by decide) (by decide : 1*12 ≤ 1*12) hp
  have h₂ : x K^18 ∣ zoom 1 1 (center z Q) := numerator
    (hu.degree (by decide) (by decide)) (Source.zero h₁ (by decide))
  have h₃ : x K^3 ∣ zoom 1 1 (center z ((y K^2-C (z^2))^3)) := by
    rw [map_pow (center z),map_pow (zoom 1 1)]
    apply pow_dvd_pow_of_dvd
    exact ⟨x K*y K^2+2*y K*C z,by simp [center,zoom]; ring⟩
  rw [map_mul (center z),map_mul (zoom 1 1)] at hu
  have hv := hu.cancel (by decide : 20 < 21) (by
    rw [show 20+1 = 3+18 from rfl,pow_add]
    exact mul_dvd_mul h₃ h₂)
  rw [show (20:ℕ) = 1*9+1*(12-1) from rfl,entry_zoom 1 (by decide : 0 < 1),
    shift_entry hw.low (by decide)] at hv
  exact hv

variable [IsAlgClosed K]

theorem Data.reverse_moment (h : Data P Q R f J) (t : Twin P z) :
    ∃ W, Piece P (weight z*Q) P W 24 30 ∧ entry W 5 23 = 0 := by
  have hp : Bound (dir 2 1) P 24 := t.level
  obtain ⟨A,ht,he⟩ := h.guide (by decide) (by decide)
    (top_of_mem hp h.vertex (by norm_num [wt_idx]))
  have hq : Bound (dir 2 1) Q 36 := ht.bound.mono (by omega)
  have hz := bound_of_homogeneous (weight_hom z)
  have hv : Bound (dir 2 1) (weight z*Q) 42 := hz.mul hq
  obtain ⟨b,hb⟩ := bound_exists (weight z*Q) (axis 1)
  obtain ⟨L,W,hw,hW,hl,hr⟩ := h.table.monic.divide_dir (by decide) hp hv hb
  refine ⟨W,whole h.table.monic hW ⟨L,by rw [hw,add_sub_cancel_right]⟩ _,?_⟩
  have hm : MonicY (reindex (dir 2 1) 24 1 P) 24 :=
    h.table.monic.dir_invert hp (by decide)
  have hd : reindex (dir 2 1) 24 1 P ∣
      reindex (dir 2 1) 42 1 (weight z*Q)-reindex (dir 2 1) 42 1 W := by
    refine ⟨reindex (dir 2 1) 18 1 L,?_⟩
    have hL : Bound (dir 2 1) L 18 := hl
    rw [← hp.reindex_mul hL,hw,map_add,add_sub_cancel_right]
    rfl
  have hw' := whole hm (reindex_y 42 hW) hd 34
  have ho : (border (reindex (dir 2 1) 24 1 P)).rootMultiplicity z = 12 := by
    rw [hp.border_reindex]; exact t.order
  obtain ⟨B,V,hh,hB,he'⟩ := Piece.mirror_value (m := 12) hw' (by decide) hm.border_degree
    (fixed (n := 24) ⟨12,rfl⟩ hp) (fixed (n := 42) ⟨21,rfl⟩ hv) t.nz ho
    ⟨17,rfl⟩ (by decide : 9 < 34) ⟨4,rfl⟩
  rw [show (42:ℤ) = 6+36 from rfl,hz.reindex_mul hq,weight_rev] at hh
  have hs := h.source.dir_change (by decide) hp hq (by decide) (by decide)
  have hk := cancel_pole hh hB t.sharp hs
  rw [← hr.dir_entry (u := 9) (by decide) (by decide)]
  exact he'.trans (by rw [show 12-1 = (11:ℕ) from rfl,hk,mul_zero])

end J2.Eightfold
