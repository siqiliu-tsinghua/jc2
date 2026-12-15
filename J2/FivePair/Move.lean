module

public import J2.FivePair.First
public import J2.Local.Improve

/-! # Realizing both first-order corrections on the original chart -/

@[expose] public section
noncomputable section
namespace J2.FivePair
open Polynomial GD Residue Poles

variable {K : Type*} [Field K] {P Q R S G B W : Plane K} {f : Polynomial K}
    {a b c d e u v t z J : K} {i j k l r s m n E F N : ℕ}

variable {L M H U V W : Plane K → K}

variable {A D T U₀ V₀ f₀ g₀ : K[X]} {u₀ : K}


def move (a : K) := subst (x K) (shiftY 1 a)
def adjust (P Q : Plane K) (c : K) := Q-MvPolynomial.C c*(x K^4*P)

theorem move_border (a : K) (P : Plane K) : border (move a P) = border P := by
  rw [move,border_subst]
  simp [shiftY]

theorem move_one (a : K) (P : Plane K) :
    coeffX (move a P) 1 = coeffX P 1+C a*derivative (border P) := by
  rw [← border_dx,← border_dx,← border_dy]
  have h : MvPolynomial.pderiv 0 (move a P) =
      move a (MvPolynomial.pderiv 0 P)+move a (MvPolynomial.pderiv 1 P)*MvPolynomial.C a := by
    simp [move,pderiv_subst,shiftY,x,y]
  rw [h,map_add,map_mul,move_border,move_border,border_C,mul_comm]

theorem move_low (h : Low m P) (a : K) : Low m (move a P) :=
  h.subst (bound_x _ _) (bound_shiftY (by rw [inward_zero,inward_one]; norm_num) a)

theorem move_side (hp : Low m P) (a : K) :
    side m (move a P) = move a (side m P) := by
  have h (U : Plane K) (hu : Low m U) : zoom 3 4 U = x K^(3*m)*side m U :=
    zoom_eq (m := 3*m) (by push_cast; exact hu)
  have he : zoom 3 4 (move a P) = move a (zoom 3 4 P) := by
    simp only [move,zoom,shiftY,subst_subst,subst_x,map_mul,map_pow,map_add,subst_y,subst_C]
    congr 2
    ring
  rw [h _ (move_low hp a),h _ hp,map_mul,map_pow,show move a (x K) = x K by simp [move]] at he
  exact mul_left_cancel₀ (pow_ne_zero _ (MvPolynomial.X_ne_zero 0 : x K ≠ 0)) he

theorem adjust_low (hp : Low 20 P) (hq : Low 25 Q) (c : K) : Low 25 (adjust P Q c) := by
  apply hq.sub
  exact ((((bound_x K _).pow 4).mul hp).C_mul c).mono (by rw [inward_zero]; norm_num)

theorem adjust_side (hp : Low 20 P) (hq : Low 25 Q) (c : K) :
    side 25 (adjust P Q c) = side 25 Q-MvPolynomial.C c*(x K*side 20 P) := by
  have h : zoom 3 4 P = x K^60*side 20 P := zoom_eq (m := 60) hp
  have g : zoom 3 4 Q = x K^75*side 25 Q := zoom_eq (m := 75) hq
  have he : zoom 3 4 (adjust P Q c) = x K^75*side 25 (adjust P Q c) :=
    zoom_eq (m := 75) (adjust_low hp hq _)
  apply mul_left_cancel₀ (pow_ne_zero 75 (MvPolynomial.X_ne_zero 0 : x K ≠ 0))
  rw [← he,adjust,map_sub,map_mul,map_mul,map_pow,h,g,zoom,subst_C,subst_x]
  ring

theorem move_source (hj : localJac 16 20 P Q = MvPolynomial.C J*x K^33) (a c : K) :
    localJac 16 20 (move a P) (move a (adjust P Q c)) = MvPolynomial.C J*x K^33 := by
  have h₁ := localJac_cancel (E := 16) (F := 20) (T := 20) (s := 1) (r := 1)
    (by decide) (by decide) c P Q
  norm_num [hj] at h₁
  rw [move,localJac_subst_y,adjust,h₁,map_mul,map_pow,subst_C,subst_x,
    show MvPolynomial.pderiv 1 (shiftY 1 a) = 1 by simp [shiftY,x,y],mul_one]

theorem first_fixed (hp : Low 20 P) (hq : Low 25 Q) (a c : K)
    (h₀ : coeffX (side 20 P) 1+C a*derivative (border (side 20 P)) = 0)
    (h₁ : coeffX (side 25 Q) 1+C a*derivative (border (side 25 Q))-C c*border (side 20 P) = 0) :
    let U := side 20 (move a P)
    let V := side 25 (move a (adjust P Q c))
    border U = border (side 20 P) ∧ border V = border (side 25 Q) ∧
      coeffX U 1 = 0 ∧ coeffX V 1 = 0 := by
  dsimp only
  have hh : coeffX (MvPolynomial.C c*(x K*side 20 P)) 1 = C c*border (side 20 P) := by
    have he : coeffX (x K*side 20 P) 1 = border (side 20 P) := by
      simpa only [pow_one,coeffX_zero] using coeffX_pad (side 20 P) 1 0
    ext i
    rw [coeffX_coeff,coeff_C_mul,← he,coeffX_coeff,entry,entry,MvPolynomial.coeff_C_mul]
  rw [move_side hp,move_side (adjust_low hp hq c),adjust_side hp hq,move_border,
    move_border,move_one,move_one,h₀,coeffX_sub,hh]
  simp only [map_sub,map_mul,border_x,zero_mul,mul_zero,sub_zero]
  exact ⟨trivial,trivial,trivial,by linear_combination h₁⟩

end J2.FivePair
