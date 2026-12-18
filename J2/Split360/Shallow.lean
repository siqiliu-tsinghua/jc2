module

public import J2.Split360.Dense
public import J2.RationalMoment.Segment

/-! # The first incoming side at the light horizontal root -/

@[expose] public section
noncomputable section
namespace J2.Split360
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H U V T B W G : Plane K} {z u v a b t w e x₀ y₀ J : K}
    {f g p L : K[X]} {m n i j k l N : ℕ} {M : ℕ → K[X]}
    {A D : K[X]} {r s c d E F : ℕ}

omit [CharZero K] [IsAlgClosed K] in
theorem lowerHit {u v : ℕ} (s : Segment P 3 5 15 m n u v l) :
    entry P (3*m) (3*n) ≠ 0 := by
  have he : (u:ℤ)*↑(3*n:ℕ)-v*↑(3*m:ℕ) = ↑(3:ℕ)*((u:ℤ)*15-v*5) := by
    rw [mixed_scaled,s.level]; rfl
  have hm := mixed_left_mem (homogeneous_face _ _ _) s.up s.bottom he
  exact MvPolynomial.mem_support_iff.mp (mem_face_iff.mp hm).1

theorem Board.shallow (h : Board P Q T b e u v J) :
    let R := center e (topY 45 (MvPolynomial.C u*P))
    (∀ i j : ℕ, i+2*j < 30 → entry R i j = 0) ∧ ¬ Light.Deep 3 45 R := by
  let R := center e (topY 45 (MvPolynomial.C u*P))
  have he (i j k : ℕ) (hi : i+k = 45) :
      entry R i j = u*entry (translateX e P) j k := by
    rw [show R = _ from rfl,← coeffX_coeff,coeffX_center,
      topRow ((h.horizontal.minimal.horizontal h.horizontal.left).bound.C_mul u) hi,
      slice_scale,mul_comp,C_comp,coeff_C_mul,← slice_translateX,slice_coeff]
  have hd (i j k : ℕ) (hi : i+k = 45) (hm : entry (translateX e P) j k ≠ 0) (hj : i+3*j < 45) :
      ¬Light.Deep 3 45 R := by
    intro H
    have hv := H _ (MvPolynomial.mem_support_iff.mpr ((he i j k hi).trans_ne
      (mul_ne_zero h.firstUnit hm)))
    rw [wt_inward,idx_left,idx_right] at hv
    omega
  have hs := h.horizontal
  have g := hs.translate e
  have hh := hs.bottom e
  rw [h.simple] at hh
  obtain ⟨_,_,hr⟩ := Opposite.first_slope g.minimal g.data.left_pos (by decide : 0 < 5)
    (g.minimal.horizontal g.left) hh
  obtain ⟨u,v,hc,hg⟩ := Opposite.primitive hr
  obtain ⟨m,n,l,s⟩ := hg.segment hc g.minimal g.data
  have hw (i j : ℕ) (hi : i+2*j < 30) (hn : entry R i j ≠ 0) :
      (u:ℤ)*↑(45-i:ℕ)-v*j ≤ ↑(3:ℕ)*((u:ℤ)*15-v*5) := by
    rw [he i j (45-i) (by omega)] at hn
    have hx := s.top.bound _ (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hn))
    rwa [wt_mixed,idx_left,idx_right] at hx
  rcases s.five g.minimal g.data with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩
  · refine ⟨?_,hd 30 _ _ rfl (lowerHit s) (by decide)⟩
    intro i j hi
    by_contra hn
    have := hw i j hi hn
    omega
  refine ⟨?_,hd 24 _ _ rfl (lowerHit s) (by decide)⟩
  intro i j hi
  by_contra hn
  have := hw i j hi hn
  omega

end J2.Split360
