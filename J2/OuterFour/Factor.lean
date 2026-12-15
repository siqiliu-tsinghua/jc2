module

public import J2.OuterFour.Test
public import J2.GD.Jet.FreeOrbit
public import J2.Good.Newton

/-! # Removing the fourfold orbit and covering the possible poles of the second correction -/

@[expose] public section
noncomputable section
namespace J2.OuterFour
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K]
    {P Q R T U V W : Plane K} {J a b z c d s l t w : K}
    {p q e g N A B F L D M f u v h : K[X]} {m n k i j : ℕ}

open Good Variation

open GD Opposite SevenPairs
variable {H E S : K[X]} {α : K}

/-- The simple orbit representatives that remain after division by the
fourfold factor. Their number is one or three. -/
structure Residual (L H : K[X]) (α : K) (n : ℕ) : Prop where
  mult : L = (X-C α)^4*H
  monic : H.Monic
  degree : H.natDegree = n
  zero : H.eval 0 ≠ 0
  point : H.eval α ≠ 0
  span : rad L = (X-C α)*H

theorem Split.factored [CharZero K] [IsAlgClosed K] (e : Split g L j) (S : Stage P Q a g)
    (hw : w ≠ 0) (hz : g.rootMultiplicity w = 4) :
    ∃ H, Residual L H (w^2) (3-j/2) := by
  classical
  have hl : L.Monic := by
    have hf := S.monic
    rw [Monic,e.split,leadingCoeff_mul,(monic_X_pow _).leadingCoeff,one_mul,
      leadingCoeff_expand e.pp] at hf
    exact hf
  rw [e.order hw] at hz
  obtain ⟨H,hH,hp⟩ := order_factor e.ne (w^2)
  rw [hz] at hH
  have hm := ((monic_X_sub_C (w^2)).pow 4).of_mul_monic_left (hH ▸ hl)
  have hd : H.natDegree = 3-j/2 := by
    have hu := e.total
    rw [S.degree,hH,natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) hm.ne_zero,
      natDegree_pow,natDegree_X_sub_C] at hu
    omega
  have ht : H.eval 0 ≠ 0 := by
    intro hs
    apply e.nz
    rw [hH,eval_mul,hs,mul_zero]
  refine ⟨H,hH,hm,hd,ht,hp,?_⟩
  symm
  apply eq_of_monic_of_dvd_of_natDegree_le (rad_monic L) ((monic_X_sub_C _).mul hm)
  · apply rad_dvd e.ne
    intro z hs
    simpa [IsRoot,hH] using hs
  have he : L.roots.toFinset.card = (masses L).length := by simp [masses]
  rw [rad_degree,he,natDegree_mul (X_sub_C_ne_zero _) hm.ne_zero,natDegree_X_sub_C,hd]
  rcases e.shape with ⟨rfl,he⟩ | ⟨rfl,he⟩ <;> rw [he] <;> decide

def cover (α : K) (j : ℕ) := X^(j/4)*(X-C α)^2

theorem Split.covers [CharZero K] (e : Split g L j) (r : Residual L H α (3-j/2)) :
    Covers g (expand K 2 (cover α j)) := by
  intro z hz
  have hh : cover α j ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero)
    (pow_ne_zero _ (X_sub_C_ne_zero _))
  rw [expand_eq_comp_X_pow]
  by_cases hn : z = 0
  · subst z
    rw [e.order_zero] at hz
    subst j
    have hx := (expand_ne_zero (by decide : 0 < 2)).mpr hh
    rw [expand_eq_comp_X_pow,cover,show 4/4 = (1:ℕ) by decide,pow_one,mul_comp,X_comp] at hx
    rw [cover,show 4/4 = (1:ℕ) by decide,pow_one,mul_comp,X_comp,
      rootMultiplicity_mul hx,order_pow X_ne_zero,row_order_zero,natTrailingDegree_X]
    omega
  have he : z^2 = α := by
    by_contra ht
    rw [e.order hn,r.mult,rootMultiplicity_mul (mul_ne_zero
      (pow_ne_zero _ (X_sub_C_ne_zero _)) r.monic.ne_zero),
      rootMultiplicity_eq_zero (by simp [sub_eq_zero,ht]),zero_add] at hz
    have := order_le_degree H (z^2)
    rw [r.degree] at this
    omega
  rw [order_comp_pow hh hn (by decide),he,cover,rootMultiplicity_mul hh,
    rootMultiplicity_X_sub_C_pow]
  omega

end J2.OuterFour
