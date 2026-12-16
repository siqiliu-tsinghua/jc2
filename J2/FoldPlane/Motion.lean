module

public import J2.FoldPlane.Vary

/-! # Simultaneous fourth-row variation of the two companion equations -/

@[expose] public section
noncomputable section
namespace J2.FoldPlane
open MvPolynomial Residue Fold

variable {K : Type*} [Field K] {P Q R U V W : Plane K} {J b z : K}
    {i j k m n r s a d : ℕ}
variable {H : Polynomial K} {A B D E M N : Plane K}

theorem sq_mul (r : ℕ) (A M : Plane K) :
    cross 8 (4+r) (A^2) (A*M) = 2*A^2*cross 4 r A M := by
  rw [cross_swap,show cross (4+r) 8 (A*M) (A^2) = _ from cross_sq (4+r) 4 _ _,
    cross_swap (4+r) 4,cross_mul,cross_self]
  ring

theorem sq_sq (A M : Plane K) :
    cross 8 18 (A^2) (A^2*M) = 2*A^3*cross 4 10 A M := by
  rw [cross_swap,show cross 18 8 (A^2*M) (A^2) = _ from cross_sq 18 4 _ _,
    cross_swap 18 4,show cross 4 18 A (A^2*M) = _ from cross_mul 4 8 10 _ _ _,
    show cross 4 8 A (A^2) = _ from cross_sq 4 4 A A,cross_self]
  ring

theorem vary_p (A M : Plane K) :
    cross 4 18 (2*A) (A^2*M)+cross 8 14 (A^2) (2*(A*M)) = 6*A^2*cross 4 10 A M := by
  rw [cross_swap,show (2:Plane K) = C 2 by rw [map_ofNat],cross_scale,cross_scale,map_ofNat,
    cross_swap 18 4,show cross 4 18 A (A^2*M) = _ from cross_mul 4 8 10 A _ M,
    show cross 4 8 A (A^2) = _ from cross_sq 4 4 A A,cross_self,
    show cross 8 14 (A^2) (A*M) = _ from sq_mul 10 A M]
  ring

theorem vary_q (A M : Plane K) :
    cross 8 18 (3*A^2) (A^2*M)+cross 12 14 (A^3) (2*(A*M)) = 12*A^3*cross 4 10 A M := by
  rw [cross_swap,show (3:Plane K) = C 3 by rw [map_ofNat],
    show (2:Plane K) = C 2 by rw [map_ofNat],cross_scale,cross_scale,map_ofNat,map_ofNat,
    cross_swap 18 8,sq_sq,cross_swap 12 14,
    show cross 14 12 (A*M) (A^3) = _ from cross_cube 14 4 _ _,cross_swap 14 4,
    show cross 4 14 A (A*M) = _ from cross_mul 4 4 10 A A M,cross_self]
  ring

variable [CharZero K]

theorem Source.leading (h : Source P Q W J) (ha : border A ≠ 0)
    (hp : Agree 3 P (A^2)) (hq : Agree 3 Q (A^3)) (hw : Agree 3 W (A^2*M)) :
    Agree 3 (cross 4 10 A M) (y K^11) := by
  have he := hp.cross 8 18 hw
  rw [h.uw,sq_sq] at he
  have hh := he.symm.trans ((Agree.refl _).mul hq)
  rw [show 2*y K^11*A^3 = 2*A^3*y K^11 by ring] at hh
  exact hh.cancel_left (by rw [map_mul,map_ofNat,map_pow]; simp [ha])

theorem Source.move (h : Source P Q W J) (ha : border A ≠ 0)
    (hp : Agree 3 P (A^2)) (hq : Agree 3 Q (A^3)) (hw : Agree 3 W (A^2*M))
    (hu : Agree 7 U (P+step z*(2*A))) (hv : Agree 7 V (Q+step z*(3*A^2)))
    (he : Agree 7 E (W+step z*(2*(A*M)))) :
    Agree 7 (cross 8 18 U E) (2*y K^11*V) ∧
    Agree 7 (cross 12 18 V E) (3*y K^11*U^2) := by
  have hm := h.leading ha hp hq hw
  constructor
  · have ht := ((Agree.refl (2*A)).cross 4 18 hw).add
      (hp.cross 8 14 (.refl (2*(A*M))))
    rw [vary_p] at ht
    have hb := (ht.trans ((Agree.refl _).mul hm)).raise (step_dvd z)
    have hx := (hu.cross 8 18 he).trans (vary 4 14 P W (2*A) (2*(A*M)) z)
    rw [h.uw] at hx
    refine (hx.trans ((Agree.refl _).add hb)).trans ?_
    rw [show 2*y K^11*Q+step z*(6*A^2*y K^11) = 2*y K^11*(Q+step z*(3*A^2)) by ring]
    exact (Agree.refl _).mul hv.symm
  have ht := ((Agree.refl (3*A^2)).cross 8 18 hw).add
    (hq.cross 12 14 (.refl (2*(A*M))))
  rw [vary_q] at ht
  have hb := (ht.trans ((Agree.refl _).mul hm)).raise (step_dvd z)
  have hx := (hv.cross 12 18 he).trans (vary 8 14 Q W (3*A^2) (2*(A*M)) z)
  rw [h.vw] at hx
  have h₂ : Agree 7 ((P+step z*(2*A))^2) (P^2+step z*(4*A^3)) := by
    have hd : x K^7 ∣ step z^2 := (pow_dvd_pow _ (by decide : 7 ≤ 4*2)).trans (by
      rw [pow_mul]; exact pow_dvd_pow_of_dvd (step_dvd z) 2)
    have hy := mul_dvd_mul (step_dvd z) (show x K^3 ∣ P-A^2 from hp)
    rw [← pow_add] at hy
    rw [Agree,show (P+step z*(2*A))^2-(P^2+step z*(4*A^3)) =
      step z^2*(4*A^2)+step z*(P-A^2)*(4*A) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hd _) (dvd_mul_of_dvd_left hy _)
  refine (hx.trans ((Agree.refl _).add hb)).trans ?_
  rw [show 3*y K^11*P^2+step z*(12*A^3*y K^11) = 3*y K^11*(P^2+step z*(4*A^3)) by ring]
  exact (Agree.refl _).mul ((hu.pow 2).trans h₂).symm

end J2.FoldPlane
