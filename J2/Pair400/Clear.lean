module

public import J2.Pair400.Far
public import J2.Residue.Column

/-! # 同时清除两个有限重根处的分母 -/

@[expose] public section
noncomputable section
namespace J2.Pair400
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] {P Q U V R S T H : Plane K}
    {a b c d e t z w J : K} {f g p q : K[X]} {i j m n l r s k : ℕ}

def Raised (p : K[X]) (n : ℕ) (P R : Plane K) :=
  scaleY (p^5) R = along (p^n)*P

theorem scale_twice (p q : K[X]) (R : Plane K) :
    scaleY p (scaleY q R) = scaleY (p*q) R := by
  apply slice_ext
  intro j
  rw [slice_scaleY,slice_scaleY,slice_scaleY,mul_pow,mul_assoc]

theorem Raised.column (h : Bound (mixed 5 1) P n) :
    Raised X n P (reindex (mixed 5 1) n 1 P) := by
  rw [Raised,map_pow,along_X]
  exact h.undo_column

theorem Raised.shift (h : Raised f n P U) (d : K) :
    Raised (f.comp (X+C d)) n (translateX d P) (translateX d U) := by
  have he := congrArg (translateX d) h
  rw [map_mul,translateX_along,pow_comp] at he
  unfold Raised
  rw [← he]
  apply slice_ext
  intro j
  rw [slice_translateX,slice_scaleY,slice_scaleY,slice_translateX,mul_comp,pow_comp,pow_comp]

theorem shift_twice (d e : K) (P : Plane K) :
    translateX d (translateX e P) = translateX (d+e) P := by
  simp only [translateX,subst_subst,subst_y,map_add,subst_x,subst_C,add_assoc]

theorem Raised.slices (h : Raised f n P U) (j : ℕ) : (f^5)^j*slice U j = f^n*slice P j := by
  rw [← slice_scaleY,h,slice_along_mul]

theorem Raised.both (h : Raised f n P U) (k : Raised g n P V)
    (hf : f ≠ 0) (hg : g ≠ 0) (hc : IsCoprime f g) (hp : Bound (axis 1) P m) :
    ∃ R : Plane K, Raised (f*g) n P R := by
  have hb : Bound (axis 1) (along ((f*g)^n)*P) (↑m) :=
    ((along_bound _).mul hp).mono (by simp)
  refine scaleY_dvd (pow_ne_zero 5 (mul_ne_zero hf hg)) hb ?_
  intro j _
  rw [slice_along_mul,mul_pow,mul_pow,mul_pow,← pow_mul,← pow_mul]
  apply hc.pow.mul_dvd
  · rw [mul_comm (f^n),mul_assoc,← h.slices,pow_mul]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  rw [mul_assoc,← k.slices,pow_mul]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

theorem Raised.cancel (h : Raised (f*g) n P R) (k : Raised f n P U) (hf : f ≠ 0) :
    Raised g n U R := by
  apply scaleY_injective (pow_ne_zero 5 hf)
  rw [scale_twice,← mul_pow,h,map_mul,scaleY_along,k,mul_pow,map_mul]
  ring

theorem scale_translate (f p : K[X]) (R : Plane K) :
    scaleY f (translateY (f*p) R) = translateY p (scaleY f R) := by
  simp only [scaleY,translateY,subst_subst,subst_x,map_add,map_mul,subst_along,subst_y,mul_add]

theorem Raised.translate (h : Raised f n P R) (p : K[X]) :
    Raised f n (translateY p P) (translateY (f^5*p) R) := by
  rw [Raised,scale_translate,h,map_mul]
  simp only [translateY,subst_along]

end J2.Pair400
