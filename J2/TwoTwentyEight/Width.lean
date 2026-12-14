module

public import J2.TwoTwentyEight.Fifth
public import J2.Moment.Diagonal
public import J2.GD.NegativeLight

/-! # Three orders of common translation on the nonzero diagonal -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyEight
open Polynomial Moment Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R H : Plane K}
    {f g : Polynomial K} {J z : K} {M T : Polynomial K} {Z : Plane K} {ε : K} {i k l : ℕ} {D E U V : Polynomial K} {N : Polynomial K}

theorem diagonal_width (hp : Box P 8 32) (hq : Box Q 12 48)
    (hj : localJac 8 12 P Q = MvPolynomial.C J*x K^17) (hJ : J ≠ 0)
    (ht : Bound (dir 1 1) P 32) (hz : z ≠ 0)
    (hr : (faceCol (dir 1 1) 32 P).rootMultiplicity z = 8) :
    ∃ G, Light.Deep 3 24 (move G (Moment.turn 8 32 P)) := by
  have ho := hp.turn_eqn hq hj (j := 2) (by decide)
  let A := Moment.turn 8 32 P
  let B := Moment.turn 12 48 Q
  have he : localJac (↑(32:ℕ)) (↑(48:ℕ)) A B = x K^79*(MvPolynomial.C (-J)*y K^2) := by
    change localJac 32 48 A B = MvPolynomial.C (-J)*x K^79*y K^2 at ho
    change localJac 32 48 A B = _
    rw [ho]; ring
  have ha := hp.diagonal_turn_bound ht
  have hu := GD.unit_zoom (a := 1) (b := 1) (k := 8) ha (by decide : 1*8 ≤ 1*32)
    (by decide : 1*8 ≤ 1+1*79) he
  have hc : localJac 24 48 (center z (blow A 8)) (center z (zoom 1 1 B)) =
      x K^74*(MvPolynomial.C (-J)*(y K+MvPolynomial.C z)^2) := by
    rw [Nat.cast_one (R := K)] at hu
    change localJac 24 48 (blow A 8) (zoom 1 1 B) =
      x K^72*(MvPolynomial.C (1:K)*zoom 1 1 (MvPolynomial.C (-J)*y K^2)) at hu
    rw [center,localJac_subst_y,hu]
    simp [zoom,y]
    ring
  have hs := hp.start ht (by decide) hz hr (by decide)
  obtain ⟨W,path,_,hw⟩ := GD.negative_until (E := 24) (F := 48) (c := 2) hs
    (by decide) (by decide) hc (by simp [hz,hJ]) (by decide : 16 ≤ 24) (by decide +kernel)
  obtain ⟨p,_,rfl⟩ := Light.arc path
  refine lift_width (l := 2) ha ⟨p,?_⟩
  intro d hd
  have := hw d hd
  rw [wt_inward] at this ⊢
  omega

theorem Twin.alternative (h : Twin P Q R f J) (hp : Bound (axis 0) P 8) :
    Bound (dir 2 1) P 32 ∨ ∃ G, Light.Deep 3 24 (move G (Moment.turn 8 32 P)) := by
  have hz := h.leftRoot
  obtain ⟨p,q⟩ := h.boxes hp
  have ho := h.witness (z := 0) (by decide) (by decide) (by decide) (by decide)
    (by omega) (by omega) h.pole
  have h₁ : Level (dir 1 1) P 32 := by
    rcases ho.toOuterOrders.capped_face hp (by decide) (t := 4) rfl h.table.first with
      h₄|⟨i,hi,hi',hb,_⟩
    · intro d hd
      have := h₄ _ hd
      rw [wt_dir,dir_one] at this ⊢
      omega
    intro d hd
    have := hb _ hd
    rw [wt_dir,dir_one] at this ⊢
    have := Nat.le_mul_of_pos_right (d 0) hi
    omega
  rcases ho.short_root rfl (p := 1) (by decide) (by decide) h₁ hp with hm|⟨z,hz,hr⟩
  · exact .inl (ho.jump_four rfl (p := 1) (by decide) (by decide) h₁ hm)
  exact .inr (diagonal_width p q h.equation h.jn h₁ hz hr)

end J2.TwoTwentyEight
