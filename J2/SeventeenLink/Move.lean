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
    {n m i j l k d : ℕ} {c : ℤ}

theorem lift_shift (p : K[X]) (z : K)
    (h : Bound (inward ↑d ↑(1:ℕ)) P (-((↑d:ℤ)*m)))
    (ht : reindex (inward ↑d ↑(1:ℕ)) (-((↑d:ℤ)*m)) 1 P = U) :
    zoom d 1 (translateY (X^d*(p+C z)) P) =
      x K^(d*m)*center z (translateY p U) := by
  rw [← Nat.cast_mul] at h ht
  have he := zoom_eq h
  rw [ht] at he
  have hg : zoom d 1 (translateY (X^d*(p+C z)) P) =
      center z (translateY p (zoom d 1 P)) := by
    simp only [zoom,translateY,center,pow_one,subst_subst,subst_x,map_add,subst_y,
      subst_along,map_mul,map_pow,along_X,along_C,subst_C]
    congr 2
    ring
  rw [hg,he]
  simp [translateY,center]

theorem limits (h : zoom d 1 P = x K^(d*m)*U) (hp : Bound (axis 0) U n)
    (he : d*m+n = d*l) : Level (dir 1 d) P l := by
  have hb : Bound (axis 0) (zoom d 1 P) (↑(d*m+n:ℕ)) := by
    rw [h]
    exact (((bound_x _ _).pow _).mul hp).mono (by simp [axis])
  intro t hd
  have ht : entry (zoom d 1 P) (1*t 0+d*t 1) (t 1) ≠ 0 := by
    rw [entry_zoom _ (by decide : 0 < 1),entry,idx_eta]
    exact MvPolynomial.mem_support_iff.mp hd
  have hh := hb _ (MvPolynomial.mem_support_iff.mpr ht)
  rw [wt_axis,idx_left,he] at hh
  rw [wt_dir,dir_one]
  push_cast at hh
  rw [mul_comm (l:ℤ)]
  rw [mul_comm (d:ℤ) (t 1:ℤ)] at hh
  omega

theorem read_at (h : zoom d 1 P = x K^(d*m)*U) :
    Bound (inward ↑d ↑(1:ℕ)) P (-((↑d:ℤ)*m)) ∧
    reindex (inward ↑d ↑(1:ℕ)) (-((↑d:ℤ)*m)) 1 P = U := by
  rw [← Nat.cast_mul]
  have hp := deep_of_zoom (show x K^(d*m) ∣ zoom d 1 P from ⟨U,h⟩)
  refine ⟨hp,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero (d*m) (MvPolynomial.X_ne_zero 0 : x K ≠ 0))
  exact (zoom_eq hp).symm.trans h

theorem product (h : zoom d 1 Q = x K^(d*n)*V) (j : ℕ) :
    zoom d 1 (y K^j*Q) = x K^(d*(j+n))*(y K^j*V) := by
  rw [map_mul,map_pow,show zoom d 1 (y K) = x K^d*y K from subst_y _ _,h,
    mul_pow,← pow_mul,mul_add,pow_add]
  ring

theorem translated (h : Source P Q m n c) (p : K[X]) :
    Source (translateY p P) (translateY p Q) m n c := by
  obtain ⟨b,hb⟩ := h
  refine ⟨b,?_⟩
  rw [translateY,localJac_subst_y,hb]
  simp [along_dy,y]

end J2.SeventeenLink
