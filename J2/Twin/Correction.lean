module

public import J2.Twin.Rows

/-! # The four homogeneous corrections to Q² − P³ -/

@[expose] public section
noncomputable section
namespace J2.Twin
open MvPolynomial Poles Residue

variable {K : Type*} [Field K] {P Q A B U V R : Plane K} {z J : K}
    {n i j r s k e : ℕ}

structure Correction (K : Type*) where
  a : K
  b : K
  c : K
  d : K

namespace Correction

def value (h : Correction K) (n : ℕ) (P Q : Plane K) :=
  Q^2-P^3-C h.a*(x K^n*(P*Q))-C h.b*(x K^(2*n)*P^2)-
    C h.c*(x K^(3*n)*Q)-C h.d*(x K^(4*n)*P)

def slope (h : Correction K) (n : ℕ) (P Q : Plane K) :=
  2*Q-C h.a*(x K^n*P)-C h.c*x K^(3*n)

theorem padded {E F G : ℤ} (he : G-F = (i:ℤ)) (P Q : Plane K) :
    localJac E G P (x K^i*Q) = x K^i*localJac E F P Q := by
  have hh := localJac_pad (show F ≤ G by omega) E P Q
  rwa [he,Int.toNat_natCast] at hh

theorem bracket (h : Correction K) (n : ℕ) (P Q : Plane K) :
    localJac (2*n) (6*n) P (h.value n P Q) =
      localJac (2*n) (3*n) P Q*h.slope n P Q := by
  have ht : localJac (2*n) (2*n) P P = 0 := by unfold localJac; ring
  have ha := localJac_pow (2*n) (3*n) P Q 2
  have hb := localJac_pow (2*n) (2*n) P P 3
  have hc := localJac_mul (2*n) (2*n) (3*n) P P Q
  simp only [show (↑(2:ℕ):ℤ)*(3*n) = 6*n by omega] at ha
  simp only [show (↑(3:ℕ):ℤ)*(2*n) = 6*n by omega,ht,mul_zero] at hb
  rw [ht,zero_mul,zero_add] at hc
  simp only [value,slope,localJac_sub,localJac_C_mul,ha,hb]
  rw [padded (F := 2*(n:ℤ)+3*n) (by omega),hc,
    padded (F := (↑(2:ℕ):ℤ)*(2*n)) (by omega),localJac_pow (2*n) (2*n) P P,ht,
    padded (F := 3*(n:ℤ)) (by omega),padded (F := 2*(n:ℤ)) (by omega),ht]
  norm_num
  ring

theorem equation (h : Correction K) (hj : localJac (2*n) (3*n) P Q = C J*x K^i) :
    localJac (2*n) (6*n) P (h.value n P Q) = x K^i*(C J*h.slope n P Q) := by
  rw [bracket,hj]; ring

theorem zoom (h : Correction K) (hp : Bound (inward 1 1) P (-10))
    (hq : Bound (inward 1 1) Q (-15)) :
    Residue.zoom 1 1 (h.value 10 P Q) =
      x K^30*h.value 5 (inner 10 P) (inner 15 Q) := by
  have hx : Residue.zoom 1 1 (x K) = x K := by simp [Residue.zoom]
  have hc (c : K) : Residue.zoom 1 1 (C c) = C c := subst_C _ _ _
  simp only [value,map_mul,map_sub,map_pow,hc,hx,zoom_eq (m := 10) hp,zoom_eq (m := 15) hq,inner]
  norm_num
  ring

theorem move (h : Correction K) (P Q W : Plane K) (n : ℕ) :
    h.value n (subst (x K) W P) (subst (x K) W Q) =
      subst (x K) W (h.value n P Q) := by simp [value]

theorem path (h : Correction K) (path : Shifts r s e k P Q U V)
    (hh : h.value n P Q = x K^i*R) :
    ∃ S, h.value n U V = x K^i*S ∧ border S = border R := by
  induction path with
  | refl => exact ⟨R,hh,rfl⟩
  | @push _ _ _ a z _ t _ _ _ ih =>
    obtain ⟨S,hs,he⟩ := ih
    rw [move,hs,map_mul,map_pow,subst_x]
    exact ⟨_,rfl,by rw [border_subst,he]; simp [shiftY,t.ap.ne']⟩

end Correction
end J2.Twin
