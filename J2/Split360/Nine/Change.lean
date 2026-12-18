module

public import J2.Split360.Nine.Positive
public import J2.Moment.Orders

/-! # Passing the order on a normalized parent to the global derivative product -/

@[expose] public section
noncomputable section
namespace J2.Split360.Nine
open Polynomial Poles Residue
open scoped Classical

open Pivot Pivot.Point
variable {K E : Type*} [Field K] [Field E] {P Q U V : Plane K} {a b z J : K}
    {f g : K[X]} {m n i j k l : ℕ} {h : Point K E}

theorem undo_face (hp : Bound (mixed ↑(3:ℕ) ↑(1:ℕ)) P (↑n)) (a : K) :
    zoom 3 1 (atFace a n P)=x K^n*(MvPolynomial.C a*P) := by
  have hz : scaleY (X^3 : K[X])=zoom 3 1 := by simp [scaleY,zoom]
  have ht := hp.undo_cover
  rw [hz,show ramify 1 P = P by simp [ramify,zoom]] at ht
  rw [atFace,map_mul,ht,show zoom 3 1 (MvPolynomial.C a)=MvPolynomial.C a by simp [zoom]]
  ring

theorem face_dilation (h : Point K E) (u : E)
    (hp : Bound (mixed ↑(3:ℕ) ↑(1:ℕ)) P (↑n)) (a : K) (hu : u ≠ 0)
    (hj : 3+k=n) :
    Scaled (u^3) 0 (u^k*h.ι a) (h.crit u (atFace a n P)) (h.crit u P) := by
  have hs : Scaled (u^3) 0 (u^n*h.ι a) (fiber h.ι u (atFace a n P)) (fiber h.ι u P) := by
    have ht := fiber_zoom h.ι u (atFace a n P) 3 1 0
    simp only [center,map_zero,add_zero,subst_id,pow_one] at ht
    rw [Scaled,← ht,undo_face hp,map_mul,map_pow,fiber_x,map_mul,fiber_C,map_mul,map_pow,
      mul_assoc]
  exact hs.deriv (pow_ne_zero _ hu) (by rw [← hj,pow_add,mul_assoc])

variable [CharZero K] [IsAlgClosed K] [IsAlgClosed E]

theorem all_roots (h : Point K E) (hi : 0 < i) (hp : Bound (axis 1) P (↑(36:ℕ)))
    (hd : (border P).natDegree=36) (Q : Plane K) :
    h.total i P Q=h.cross (h.e^i) P Q := by
  have hn := base_nz hd (by decide)
  apply h.total_cross hi hn
  apply le_antisymm
  · rw [base_degree hd]
    exact (natDegree_derivative_le _).trans (Nat.sub_le_iff_le_add.mpr (fiber_degree hp _ _))
  have hh := Multiset.card_le_card (h.portion_le i P)
  rwa [h.portion_card hi hn,← (IsAlgClosed.splits _).natDegree_eq_card_roots] at hh

theorem finite_product (h : Point K E)
    (g : Branch P Q U z 72 3 5 30 12 3 1 6 2 10)
    (hp : Bound (axis 1) P (↑(36:ℕ))) (hn : (slice P 36).eval₂ h.ι (h.e^6) ≠ 0) :
    h.cross (h.e^6) P Q = h.r^390 := by
  obtain ⟨p,q,J,hp',hq',hf⟩ := Cover.face_coordinates g
  have ht := shape g hf
  have hh := upper_pair h (pow_ne_zero 3 g.root_ne)
    (Moment.order_bound ⟨_,undo_face g.leading_left.bound p⟩)
    (Moment.order_bound ⟨_,undo_face g.leading_right.bound q⟩) ht
  have hy := (reindex_y (↑(3*6:ℕ)) (w:=mixed ↑(3:ℕ) ↑(1:ℕ)) hp).C_mul p
  have hd := (degree_at h.ι (h.e^6) hp hn).1
  rw [all_roots h (by decide : 0 < 6) (P:=atFace p (3*6) P) hy (by rw [atFace,ht.first,natDegree_pow,ht.degree])] at hh
  have hx := Scaled.whole
    (face_dilation h (h.e^6) g.leading_left.bound p (pow_ne_zero _ h.en) (k:=15) rfl)
    (face_dilation h (h.e^6) g.leading_right.bound q (pow_ne_zero _ h.en) (k:=27) rfl)
    h (pow_ne_zero _ (pow_ne_zero _ h.en)) (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ h.en))
      ((_root_.map_ne_zero h.ι).mpr hp'))
  unfold Point.cross at hh ⊢
  rw [hx,← (IsAlgClosed.splits _).natDegree_eq_card_roots,
    show (h.crit (h.e^6) P).natDegree=35 from hd,map_mul,h.constant hq',mul_one,map_pow,
    map_pow,← pow_mul,← pow_mul] at hh
  apply mul_left_cancel₀ (pow_ne_zero (6*27*35) h.rp.ne')
  rw [← pow_add]
  exact hh

end J2.Split360.Nine
