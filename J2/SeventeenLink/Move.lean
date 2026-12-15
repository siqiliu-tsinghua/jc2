module

public import J2.SeventeenLink.Link
public import J2.Residue.LevelZero

/-! # The common translation and the two weighted bounds -/

@[expose] public section
noncomputable section
namespace J2.SeventeenLink
open Polynomial Residue Poles

variable {K : Type*} [Field K]
    {P Q H L T R U V W : Plane K} {z a e w J : K} {A B f p : K[X]}
    {n m i j l k : ℕ}

theorem lift_shift (p : K[X]) (z : K)
    (h : Bound (inward ↑(2:ℕ) ↑(1:ℕ)) P (-((↑(2:ℕ):ℤ)*m)))
    (ht : reindex (inward ↑(2:ℕ) ↑(1:ℕ)) (-((↑(2:ℕ):ℤ)*m)) 1 P = U) :
    zoom 2 1 (translateY (X^2*(p+C z)) P) =
      x K^(2*m)*center z (translateY p U) := by
  rw [← Nat.cast_mul] at h ht
  have he := zoom_eq h
  rw [ht] at he
  have hg : zoom 2 1 (translateY (X^2*(p+C z)) P) =
      center z (translateY p (zoom 2 1 P)) := by
    simp only [zoom,translateY,center,pow_one,subst_subst,subst_x,map_add,subst_y,
      subst_along,map_mul,map_pow,along_X,along_C,subst_C]
    congr 2
    ring
  rw [hg,he]
  simp [translateY,center]

theorem limits (h : zoom 2 1 P = x K^(2*m)*U) (hp : Bound (axis 0) U n)
    (he : 2*m+n = 2*l) : Level (dir 1 2) P l := by
  have hb : Bound (axis 0) (zoom 2 1 P) (↑(2*m+n:ℕ)) := by
    rw [h]
    exact (((bound_x _ _).pow _).mul hp).mono (by simp [axis])
  intro d hd
  have ht : entry (zoom 2 1 P) (1*d 0+2*d 1) (d 1) ≠ 0 := by
    rw [entry_zoom _ (by decide : 0 < 1),entry,idx_eta]
    exact MvPolynomial.mem_support_iff.mp hd
  have hh := hb _ (MvPolynomial.mem_support_iff.mpr ht)
  rw [wt_axis,idx_left,he] at hh
  rw [wt_dir,dir_one]
  omega

theorem read_at (h : zoom 2 1 P = x K^(2*m)*U) :
    Bound (inward ↑(2:ℕ) ↑(1:ℕ)) P (-((↑(2:ℕ):ℤ)*m)) ∧
    reindex (inward ↑(2:ℕ) ↑(1:ℕ)) (-((↑(2:ℕ):ℤ)*m)) 1 P = U := by
  rw [← Nat.cast_mul]
  have hp := deep_of_zoom (show x K^(2*m) ∣ zoom 2 1 P from ⟨U,h⟩)
  refine ⟨hp,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero (2*m) (MvPolynomial.X_ne_zero 0 : x K ≠ 0))
  exact (zoom_eq hp).symm.trans h

theorem product (h : zoom 2 1 Q = x K^(2*n)*V) (j : ℕ) :
    zoom 2 1 (y K^j*Q) = x K^(2*(j+n))*(y K^j*V) := by
  rw [map_mul,map_pow,show zoom 2 1 (y K) = x K^2*y K from subst_y _ _,h,
    mul_pow,← pow_mul,mul_add,pow_add]
  ring

theorem translated (h : Source P Q 96 144 4) (p : K[X]) :
    Source (translateY p P) (translateY p Q) 96 144 4 := by
  obtain ⟨b,hb⟩ := h
  refine ⟨b,?_⟩
  rw [translateY,localJac_subst_y,hb]
  simp [along_dy,y]

end J2.SeventeenLink
