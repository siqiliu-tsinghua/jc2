module

public import J2.TwoFiftyFive.Nine.Pull

/-! # Reflecting the half-slope bound through the quadratic exchange -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyFive.Nine
open MvPolynomial Residue

variable {K : Type*} [Field K] {P Q R T U : Plane K} {f g D : Polynomial K} {a J : K}
    {e i j m n : ℕ}
open TwoHundred.Seven (light)
open TwoTen.Ten (cross)

abbrev cornerWt := inward 1 2

def change (D : Polynomial K) (a : K) :=
  (y K+C a)^2*delta D-C (a^2)

theorem near (a : K) : Bound cornerWt (y K+C a) 0 :=
  ((bound_y K cornerWt).mono (by decide)).add (bound_C _ _)

theorem secondary (D : Polynomial K) :
    Bound cornerWt (delta D-1) (-2) := by
  rw [delta,add_assoc,add_sub_cancel_left]
  have hh := bound_x K cornerWt
  exact (hh.C_mul _).add (((hh.pow 2).C_mul _).mono (by decide))

theorem near_change (D : Polynomial K) (a : K) :
    Bound cornerWt (change D a) (cornerWt 1) ∧
    face cornerWt (cornerWt 1) (change D a) = C (2*a)*y K := by
  let r := y K^2+(y K+C a)^2*(delta D-1)
  have hr : Bound cornerWt r (-2) :=
    ((bound_y K cornerWt).pow 2).add (((near a).pow 2).mul (secondary D))
  have he : change D a = C (2*a)*y K+r := by
    unfold change r
    rw [map_mul,map_ofNat,map_pow]
    ring
  rw [he]
  refine ⟨((bound_y K cornerWt).C_mul _).add (hr.mono (by decide)),?_⟩
  rw [map_add,hr.face_zero (by decide : -2 < cornerWt 1),add_zero,face_C_mul,
    (isWeightedHomogeneous_X K cornerWt 1).weightedHomogeneousComponent_same]

variable [CharZero K]

theorem near_top {r : ℤ} (ht : Top cornerWt P r) (ha : a ≠ 0) :
    Top cornerWt (subst (x K) (change D a) P) r := by
  obtain ⟨hb,hf⟩ := near_change D a
  have hx := bound_x K cornerWt
  refine ⟨ht.bound.subst hx hb,?_⟩
  rw [ht.bound.face_subst hx hb,(isWeightedHomogeneous_X K cornerWt 0).weightedHomogeneousComponent_same,hf]
  intro hz
  have he := congrArg (subst (x K) (C (2*a)⁻¹*y K)) hz
  rw [subst_subst,map_mul,subst_C,subst_y,← mul_assoc,← map_mul,
    mul_inv_cancel₀ (by exact mul_ne_zero (by norm_num) ha),map_one,one_mul,subst_x,
    subst_id,map_zero] at he
  exact ht.ne he

theorem ExchangeData.reflected (h : ExchangeData e P T a D) :
    Bound cornerWt (center (a^2) (cross (↑(5*e:ℕ)) T)) (-↑(9*e:ℕ)) := by
  let L := center (a^2) (cross (↑(5*e:ℕ)) T)
  have he : (y K+C a)^e * subst (x K) (change D a) L =
      delta D^(2*e)*subst (x K*(y K+C a)) (y K) (center a P) := by
    have hh := congrArg (center a) h.pull_eq
    unfold L change center lift pull at *
    simp only [subst_subst,delta,map_mul,map_add,map_pow,subst_x,subst_y,subst_C,map_one,
      sub_add_cancel] at hh ⊢
    exact hh
  have hd : Bound cornerWt (delta D) 0 := by
    rw [← sub_add_cancel (delta D) 1,← C_1]
    exact ((secondary D).mono (by decide)).add (bound_C _ _)
  have hh : Bound cornerWt (x K*(y K+C a)) (cornerWt 0) :=
    (bound_x K cornerWt).mul (near a)
  have hs := ((hd.pow (2*e)).mul (h.heavy.subst hh (bound_y K cornerWt)))
  rw [← he,mul_zero,zero_add] at hs
  by_cases hz : L = 0
  · change Bound cornerWt L _
    rw [hz]
    exact bound_zero _ _
  obtain ⟨r,ht⟩ := top_exists cornerWt hz
  have hu : Top cornerWt (y K+C a) 0 := by
    refine ⟨near _,?_⟩
    rw [map_add,(bound_y K cornerWt).face_zero (by decide : cornerWt 1 < 0),zero_add]
    exact (top_C _ h.nz).ne
  have hl := ((hu.pow e).mul (near_top (D := D) ht h.nz)).le hs
  rw [mul_zero,zero_add] at hl
  exact ht.bound.mono hl

end J2.TwoFiftyFive.Nine
