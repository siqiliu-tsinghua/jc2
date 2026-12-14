module

public import J2.Pivot.Product
public import J2.Residue.Zoom

/-! # Affine transport of critical roots and their values under a local change of scale -/

@[expose] public section
noncomputable section
namespace J2.Pivot
open Polynomial Residue

variable {K L : Type*} [Field K] [Field L] {R S : Type*} [CommRing R] [CommRing S]
    {P Q : Plane K} {p q : Polynomial K} {m n i : ℕ} {a b : R} {u v : L} {z : K} {A B : ℕ}

def affine (u v : L) := C u*X+C v

theorem affine_eval (u v w : L) : (affine u v).eval w = u*w+v := by simp [affine]

theorem affine_deriv (u v : L) : derivative (affine u v) = C u := by simp [affine]

def Scaled (u v c : L) (F G : Polynomial L) : Prop :=
  F.comp (affine u v) = C c * G

variable {F G H : Polynomial L} {c d : L}

theorem Scaled.deriv (he : Scaled u v c F G) (hn : u ≠ 0) (hd : c = u*d) :
    Scaled u v d (derivative F) (derivative G) := by
  have hh := congrArg derivative he
  rw [derivative_comp,affine_deriv,derivative_C_mul,hd,map_mul,mul_assoc] at hh
  exact mul_left_cancel₀ (C_ne_zero.mpr hn) hh

theorem Scaled.roots (he : Scaled u v c F G) (hn : u ≠ 0) (hc : c ≠ 0) :
    G.roots.map (fun x => u*x+v) = F.roots := by
  rw [← roots_C_mul G hc,← show _ = _ from he]
  exact map_roots_comp_C_mul_X_add_C _ _ _ (isUnit_iff_ne_zero.mpr hn)

theorem Scaled.eval (he : Scaled u v c F G) (w : L) :
    F.eval (u*w+v) = c*G.eval w := by
  have hh := congrArg (Polynomial.eval w) he
  rw [eval_comp,affine_eval,eval_mul,eval_C] at hh
  exact hh

theorem fiber_zoom (j : K →+* L) (u : L) (P : Plane K) (a b : ℕ) (z : K) :
    fiber j u (zoom a b (center z P)) =
      (fiber j (u^b) P).comp (affine (u^a) (j z)) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [zoom,center]
  | add P Q hP hQ => rw [map_add,map_add,map_add,hP,hQ,map_add,add_comp]
  | mul_X P i ih =>
    rw [map_mul,map_mul,map_mul,ih,map_mul,mul_comp]
    fin_cases i
    · change _ * fiber _ _ (zoom _ _ (center _ (x K))) = _ * (fiber _ _ (x K)).comp _
      simp [zoom,center]
    change _ * fiber _ _ (zoom _ _ (center _ (y K))) = _ * (fiber _ _ (y K)).comp _
    simp [zoom,center,affine]

def move (z : K) (a b m : ℕ) (P : Plane K) :=
  reindex (inward a b) (-(m:ℤ)) 1 (center z P)

theorem move_scaled (j : K →+* L) (u : L)
    (hp : Bound (inward A B) (center z P) (-(m:ℤ))) :
    Scaled (u^A) (j z) (u^m) (fiber j (u^B) P) (fiber j u (move z A B m P)) := by
  rw [Scaled,← fiber_zoom,zoom_eq hp,map_mul,map_pow,fiber_x,map_pow,move]

theorem move_crit (h : Point K L) (hu : u ≠ 0)
    (hp : Bound (inward A B) (center z P) (-(m:ℤ))) (hm : A+n = m) :
    Scaled (u^A) (h.ι z) (u^n) (h.crit (u^B) P) (h.crit u (move z A B m P)) :=
  (move_scaled _ _ hp).deriv (pow_ne_zero _ hu) (by rw [← pow_add,hm])

end J2.Pivot
