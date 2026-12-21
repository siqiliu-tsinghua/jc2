module

public import J2.Pair400.Swing

/-! # 交换两个中心等同于对总次数反转 -/

@[expose] public section
noncomputable section
namespace J2.Pair400
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] {P Q U V R S T H : Plane K}
    {a b c d e t z w J : K} {f g p q : K[X]} {i j m n l r s k : ℕ}

open MvPolynomial TwoRoots
variable {L : Type*} [Field L] {φ : K →+* L} {u v τ : L} {A : ℤ}

theorem shift_at (φ : K →+* L) (u v : L) (d : K) (R : Plane K) :
    atPair φ u v (translateX d R) = atPair φ (u+φ d) v R := by
  rw [translateX,at_subst,map_add,at_x,at_C,at_y]

theorem at_flip (hd : d ≠ 0) (h : Bound (dir 1 1) R n) (φ : K →+* L)
    (hu : u ≠ 0) (ht : u-1 ≠ 0) (v : L) :
    atPair φ u v (reindex (dir 1 1) n 1 (swing d n R)) =
      atPair φ u v (swing (-d) n (translateX d R)) := by
  let Z := (u-1)*φ (-d)⁻¹
  have hn : φ d ≠ 0 := (map_ne_zero φ).mpr hd
  have hz : Z ≠ 0 := mul_ne_zero ht (by rw [map_inv₀,map_neg]; exact inv_ne_zero (neg_ne_zero.mpr hn))
  have he : (u⁻¹-1)*φ d⁻¹ = Z/u := by
    unfold Z
    rw [map_inv₀,map_inv₀,map_neg]
    field_simp
    ring
  have hx : u⁻¹/(Z/u) = u/Z+φ d := by
    have hz' : Z * φ d = 1-u := by
      unfold Z
      rw [map_inv₀,map_neg]
      field_simp
      ring
    field_simp
    linear_combination -hz'
  rw [at_reindex (swing_cap h _) _ hu,dir_zero,dir_one,zpow_neg,zpow_one,
    zpow_natCast,at_swing h _ _ _ he (div_ne_zero hz hu),
    at_swing (shift_total h d) _ _ _ (show (u-1)*φ (-d)⁻¹ = Z from rfl) hz,
    shift_at,hx,show u⁻¹*v/(Z/u) = v/Z by field_simp,← mul_assoc,← mul_pow,mul_div_cancel₀ _ hu]

theorem sub_one_ne (K : Type*) [Field K] : embed K (x K)-1 ≠ 0 := by
  rw [← map_one (embed K),← map_sub,map_ne_zero_iff _ (inj K)]
  intro he
  have := congrArg border he
  simp at this

theorem flip (hd : d ≠ 0) (h : Bound (dir 1 1) R n) :
    reindex (dir 1 1) n 1 (swing d n R) = swing (-d) n (translateX d R) := by
  apply inj K
  have he := at_flip hd h (TwoRoots.base K) (sx_ne K) (sub_one_ne K) (embed K (y K))
  rwa [TwoRoots.base,at_self] at he

def faceSide (d : K) (r : ℕ) (R : Plane K) := swing d (10*r) R

variable [CharZero K]

theorem Bridge.bounds (h : Bridge P R r d p) (hd : d ≠ 0) :
    Bound (dir 1 1) (faceSide d r R) (↑(10*r:ℕ)) ∧
    Close (faceSide d r R) r (-p.eval 0/d) ∧
    reindex (dir 1 1) (↑(10*r:ℕ)) 1 (faceSide d r R) = faceSide (-d) r (translateX d R) :=
  ⟨swing_cap h.cap _,h.here.swing h.cap hd,flip hd h.cap⟩

theorem Bridge.upper (h : Bridge P R r d p) (hd : d ≠ 0) :
    Bound (dir 2 1) (faceSide d r R) (↑(11*r:ℕ)) := by
  have hv := ((h.other.bounds (neg_ne_zero.mpr hd)).2.1).low
  obtain ⟨h₀,_,he⟩ := h.bounds hd
  rw [← he] at hv
  have hb := h₀.invert_level.reverse_slope hv
  rw [h₀.invert_twice] at hb
  norm_num at hb ⊢
  exact hb.mono (by omega)

end J2.Pair400
