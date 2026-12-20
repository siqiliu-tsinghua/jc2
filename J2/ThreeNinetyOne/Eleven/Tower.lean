module

public import J2.ThreeNinetyOne.Eleven.Transport

/-! # Removing the common sixth-order multiple of the quartic -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial Residue

variable {K : Type*} [Field K]
    {P Q R A B : Plane K} {J β δ z u v : K} {i j n m : ℕ}
    {f g a b p q t s : K[X]}

structure Tower (f g a b p q t s : K[X]) (u v z J : K) : Prop where
  top : pair 4 5 f g = C J*X^49
  left : a = drift 24 4 u v f
  right : b = drift 30 5 u v g
  second : pair 2 5 p g + pair 3 4 a b + pair 4 3 f q = C (-4*J*z)*X^51
  last : pair 1 5 t g + pair 2 4 p b + pair 3 3 a q + pair 4 2 f s = 0

theorem System.tower [CharZero K] (h : System f g a b p q t s β z J) :
    ∃ u v d : K, 43*β*u = -1 ∧ Tower f g a (b-C d*X^6*f) p (q-C d*X^6*a)
      t (s-C d*X^6*p) u v z J := by
  obtain ⟨u,v,d,hu,ha,hb⟩ := h.moves
  refine ⟨u,v,d,hu,lower_top h.top,ha,hb,?_,?_⟩
  · rw [← h.second]
    norm_num [pair,GD.radial,derivative_mul,derivative_pow,map_ofNat]
    ring
  have he := h.third_row
  norm_num [pair,GD.radial,derivative_mul,derivative_pow,map_ofNat] at he ⊢
  linear_combination he

theorem pair_linear (f g p q : K[X]) (i j k : ℕ) :
    pair i j ((k:K[X])*f-p) g = (k:K[X])*pair i j f g-pair i j p g ∧
    pair i j f ((k:K[X])*g-q) = (k:K[X])*pair i j f g-pair i j f q := by
  simp only [pair,GD.radial,derivative_sub,derivative_mul,derivative_natCast]
  constructor <;> ring

def two (E i : ℕ) (u v : K) (a p : K[X]) := 2*p-drift E i u v a
def three (E i : ℕ) (u v : K) (a p t : K[X]) :=
  3*t-drift E i u v (3*p-drift E (i+1) u v a)

theorem Tower.two (h : Tower f g a b p q t s u v z J) :
    pair 2 5 (two 24 3 u v a p) g + pair 4 3 f (two 30 4 u v b q) =
      2*(C (-4*J*z)*X^51) := by
  unfold Eleven.two
  have hl := (pair_linear p g (drift 24 3 u v a) 0 2 5 2).1
  have hr := (pair_linear f q 0 (drift 30 4 u v b) 4 3 2).2
  norm_num only at hl hr
  rw [hl,hr]
  linear_combination 2*h.second-double_null h.top h.left h.right

theorem pair_three (i j : ℕ) (f p g q : K[X]) :
    pair i j (3*f-p) g = 3*pair i j f g-pair i j p g ∧
    pair i j f (3*g-q) = 3*pair i j f g-pair i j f q := by
  simpa using pair_linear f g p q i j 3

theorem flux_three (h : f+g+a = 3*(C J*X^51)) (u v : K) :
    flux 6 u v f + flux 6 u v g + flux 6 u v a =
    3*(6*C u+8*C v*X)*(C J*X^51) := by
  have he : a = 3*(C J*X^51)-(f+g) := by linear_combination h
  rw [he]
  norm_num [flux,drift,GD.radial,derivative_mul,derivative_pow,map_ofNat]
  ring

theorem Tower.three (h : Tower f g a b p q t s u v z J) :
    pair 1 5 (three 24 2 u v a p t) g + pair 4 2 f (three 30 3 u v b q s) =
      -(3*(6*C u+8*C v*X)*(C (-4*J*z)*X^51)) := by
  let L := drift 24 3 u v a
  let R := drift 30 4 u v b
  have ht : pair 2 5 (3*p-L) g + pair 3 4 a b + pair 4 3 f (3*q-R) =
      3*(C (-4*J*z)*X^51) := by
    rw [(pair_three 2 5 p L g 0).1,(pair_three 4 3 f 0 q R).2]
    unfold L R
    linear_combination 3*h.second-double_null h.top h.left h.right
  have hl := transport 1 4 u v (3*p-L) g
  have hm := transport 2 3 u v a b
  have hr := transport 3 2 u v f (3*q-R)
  rw [← h.right,(pair_three 2 4 p L b 0).1] at hl
  rw [← h.left,(pair_three 3 3 a 0 q R).2] at hr
  change pair 1 5 (3*t-drift 24 2 u v (3*p-L)) g +
    pair 4 2 f (3*s-drift 30 3 u v (3*q-R)) = _
  rw [(pair_three 1 5 t _ g 0).1,(pair_three 4 2 f 0 s _).2]
  unfold L R at *
  linear_combination 3*h.last-hl-hm-hr-flux_three ht u v

end J2.ThreeNinetyOne.Eleven
