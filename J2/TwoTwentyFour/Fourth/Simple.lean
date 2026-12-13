module

public import J2.TwoTwentyFour.Fourth.Reverse

/-! # Reading the simple child in the common affine coordinates -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyFour.Fourth
open MvPolynomial Cover Residue TwoRoots

variable {K : Type*} [Field K] {P Q : Plane K} {e : ℕ} {a b c d t w l J : K}

def offset (w l : K) := 4*w^2*l

def traceY (w l : K) := C w+x K^2*(C l+x K*y K)

def cut (w l : K) := y K+C (w^4)+C (offset w l)*x K

theorem lift (w l : K) :
    ∃ V : Plane K, border V = Polynomial.C (4*w^3)*Polynomial.X ∧
      subst (x K^2*traceY w l) (x K^3*V) (cut w l) = traceY w l^4 := by
  let L := C l+x K*y K
  let R := 6*C w^2*L^2 + 4*C w*x K^2*L^3+x K^4*L^4 - C (offset w l)*L
  refine ⟨C (4*w^3)*y K + x K*R,by simp,?_⟩
  simp only [cut,traceY,R,L,offset,map_add,map_mul,map_pow,map_ofNat,subst_x,subst_y,subst_C]
  ring

theorem Side.zoomed (h : Side P e a b c d w l) :
    subst (x K^2*traceY w l) (traceY w l^4) (inner e P) =
      traceY w l^(2*e)*zoom 3 2 (simple w l e P) := by
  have hh := h.expand
  have he := zoom_eq (a := 5) (b := 4) h.hill
  rw [he,mul_left_comm] at hh
  have hn : x K^(30*e) ≠ 0 := pow_ne_zero _ (X_ne_zero _)
  have hh' := congrArg (subst (x K^2) (traceY w l)) (mul_left_cancel₀ hn hh)
  rw [subst_subst,map_mul,subst_x,subst_y,map_pow,subst_y,map_mul,map_pow,subst_y] at hh'
  rw [hh',zoom,simple,Sixfold.child,centerFace]
  simp only [shiftY,subst_subst,subst_x,subst_y,subst_C,map_mul,map_add,map_pow]
  rw [show -((↑(30*e:ℕ):ℤ)) = -((↑(5:ℕ):ℤ)*(e*6:ℕ)) by omega]
  congr 3
  unfold traceY
  ring

theorem Side.simple_bound [CharZero K] (h : Side P e a b c d w l) (hw : w ≠ 0) :
    Bound (inward 3 2) (subst (x K) (cut w l) (inner e P)) (-(↑(3*e:ℕ):ℤ)) := by
  obtain ⟨V,hv,he⟩ := lift w l
  have hh : ∃ R : Plane K, subst (x K^2*traceY w l) (x K^3*V)
      (subst (x K) (cut w l) (inner e P)) = x K^(3*e)*R := by
    rw [subst_subst,subst_x,he,h.zoomed,zoom_eq (a := 3) (b := 2) h.high,mul_left_comm]
    exact ⟨_,rfl⟩
  obtain ⟨R,hr⟩ := hh
  have ht : border (traceY w l) = Polynomial.C w := by simp [traceY]
  refine probe_bound (by decide) hw (by exact mul_ne_zero (by norm_num) (pow_ne_zero 3 hw))
    ht hv (T := R) ?_
  have hm := congrArg (embed K) hr
  rw [map_subst,map_mul,map_mul,map_pow,map_pow,map_mul,map_pow] at hm
  rw [readAt,inward_zero,inward_one,neg_neg,neg_neg,neg_neg,zpow_natCast,
    show (2:ℤ) = ↑(2:ℕ) from rfl,show (3:ℤ) = ↑(3:ℕ) from rfl,zpow_natCast,zpow_natCast]
  exact hm

end J2.TwoTwentyFour.Fourth
