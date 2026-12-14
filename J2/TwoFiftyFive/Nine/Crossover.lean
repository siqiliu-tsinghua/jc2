module

public import J2.TwoFiftyFive.Nine.Reflect

/-! # Crossing the exchanged bracket at infinity before the heavy-orbit substitution -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyFive.Nine
open MvPolynomial
open Residue (center)

variable {K : Type*} [Field K] {P Q R T U : Plane K} {f g D : Polynomial K} {a J : K}
    {e i j m n : ℕ}
open TwoHundred.Seven (light)
open TwoTen.Ten (cross)
variable {r s : ℤ} {B : K}

def side (n : ℤ) (P : Plane K) := (n:Plane K)*P-y K*pderiv 1 P

theorem retaining {v : Weight} (hp : Bound v P r) (n : ℤ) :
    reindex v r 0 (radial n P) = side n (reindex v r 0 P) := by
  rw [radial,map_sub,reindex_int_mul,side,reindex_partial]
  have he := (bound_x K v).reindex_mul (hp.partial 0) 0
  rw [add_sub_cancel] at he
  have hx : reindex v (v 0) 0 (x K) = y K := by
    rw [show x K = monomial (idx 1 0) 1 by simp [monomial_pair],reindex_term]
    simp [wt_pair]
  rw [he,hx]

theorem raw_cross (ht : Bound (axis 1) T 10) (hu : Bound (axis 1) U 15) :
    cross 25 (y K*localJac 4 6 T U) =
      side 4 (cross 10 T)*radial 15 (cross 15 U)-radial 10 (cross 10 T)*side 6 (cross 15 U) := by
  have he : y K*localJac 4 6 T U =
      radial 4 T*weightedEuler (axis 1) U-weightedEuler (axis 1) T*radial 6 U := by
    simp [weightedEuler,axis,localJac]
    ring
  rw [he,map_sub,cross,show (25:ℤ) = 10+15 by decide,
    (ht.radial _).reindex_mul hu.euler,ht.euler.reindex_mul (hu.radial _),
    retaining ht,retaining hu,← ht.reindex_radial,← hu.reindex_radial]
  rfl

theorem raw_rhs (hm : D.Monic) (hd : D.natDegree = 2) (J : K) :
    cross 25 (y K*(C J*x K^9*vertical D)) = C J*y K^9*(x K^22*delta D) := by
  have hv : Bound (axis 1) (vertical D) 2 := by
    intro d hh
    rw [wt_axis]
    have hl := mem_support_iff.mp hh
    rw [← idx_eta d,← entry,← coeffX_coeff,coeffX_vertical] at hl
    split at hl
    · exact_mod_cast (Polynomial.le_natDegree_of_ne_zero hl).trans hd.le
    simp at hl
  have hi : cross 2 (vertical D) = delta D := by
    open TwoTen.Ten in
      have hy : Bound (axis 1) (y K) 1 := bound_y _ _
      have ht : cross 2 (y K^2) = 1 := by
        rw [cross,show (2:ℤ) = ↑(2:ℕ)*1 by decide,hy.reindex_pow]
        exact (congrArg (· ^ 2) (cross_y (K := K))).trans (one_pow _)
      have hl : cross 2 (y K) = x K := by
        rw [cross,hy.reindex_raise (by decide : (1:ℤ) ≤ 2),show reindex _ _ _ _ = _ from cross_y]
        norm_num
      conv_lhs => rw [form hm hd]
      simp only [map_add,map_mul,map_pow,vertical_X,vertical_C,ht,delta]
      unfold cross at hl ⊢
      rw [reindex_C_mul,hl,reindex_C]
      rfl
  have hy : Bound (axis 1) (y K) 1 := bound_y _ _
  have hx : Bound (axis 1) (x K^9) 0 := (bound_x K (axis 1)).pow 9
  have hh := hy.reindex_mul ((hx.C_mul J).mul hv) 0
  have he := (hx.C_mul J).reindex_mul hv 0
  rw [reindex_C_mul] at he
  unfold cross at hi
  have hX := TwoTen.Ten.cross_x_pow (K := K) 9
  have hY := TwoTen.Ten.cross_y (K := K)
  unfold cross at hX hY
  rw [he,hY,hX,one_mul,hi] at hh
  rw [cross,(hy.mul ((hx.C_mul J).mul hv)).reindex_raise (by decide : (1:ℤ)+(0+2) ≤ 25),hh]
  change x K^22*_ = _
  ring

def shifted (n : ℤ) (B : K) (P : Plane K) := (n:Plane K)*P-(y K+C B)*pderiv 1 P

theorem center_side (n : ℤ) (B : K) (P : Plane K) :
    center B (side n P) = shifted n B (center B P) := by
  simp [center,side,shifted,pderiv_subst]

theorem center_radial (n : ℤ) (B : K) (P : Plane K) :
    center B (radial n P) = radial n (center B P) := by
  simp [center,radial,pderiv_subst]

theorem crossover (ht : Bound (axis 1) T 10) (hu : Bound (axis 1) U 15)
    (hm : D.Monic) (hd : D.natDegree = 2)
    (hj : localJac 4 6 T U = C J*x K^9*vertical D) (B : K) :
    let A := center B (cross 10 T)
    let F := center B (cross 15 U)
    shifted 4 B A*radial 15 F-radial 10 A*shifted 6 B F =
      C J*(y K+C B)^9*(x K^22*delta D) := by
  have he := congrArg (center B) (raw_cross ht hu)
  simp only [hj,raw_rhs hm hd,map_sub,map_mul,center_side,center_radial] at he
  dsimp only
  rw [← he]
  simp [center,delta]

end J2.TwoFiftyFive.Nine
