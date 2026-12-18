module

public import J2.Eleven372.Input
public import J2.Residue.Linear
public import J2.Residue.TwoValues

/-! # Opposite readings for the two heavy points -/

@[expose] public section
noncomputable section
namespace J2.Eleven372
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H T U V W : Plane K} {z w a b J u L v t : K} {f g M F A B G : K[X]}
    {i j k d n : ℕ}

def Vanishing (P T : Plane K) := ∃ U, Piece P T P U 72 40 ∧ entry U 4 71 = 0

omit [CharZero K] [IsAlgClosed K] in
theorem Vanishing.plus (h : Vanishing P T) (k : Vanishing P U) : Vanishing P (T+U) := by
  obtain ⟨S,hs,he⟩ := h
  obtain ⟨W,hw,hf⟩ := k
  exact ⟨_,hs.plus hw rfl,by rw [entry_add,he,hf,add_zero]⟩

omit [CharZero K] [IsAlgClosed K] in
theorem Vanishing.scale (h : Vanishing P T) (c : K) : Vanishing P (MvPolynomial.C c*T) := by
  obtain ⟨S,hs,he⟩ := h
  have ht := hs.scale 1 (one_ne_zero : (1:K) ≠ 0) one_ne_zero c
  simp [dilate] at ht
  exact ⟨_,ht,by rw [entry_scale,he,mul_zero]⟩

namespace Pair
variable (h : Pair P Q R f J a b)
include h

theorem test (hp : Bound (axis 0) P 9) (hj : j ≤ 6) : Vanishing P (y K^j*Q) := by
  have hz := h.zero
  have ho := (h.outer_orders (z := 0) (by decide) (by decide) (by decide)
    (by omega) (by omega)).2
  obtain ⟨S,hs⟩ := table h.table.monic (by decide) (by decide : 0 < 4) h.table.first
    (n := j+4*24) (Q := y K^j*Q) (by
      rw [Nat.cast_add,add_mul]
      exact ((bound_y K _).pow j).mul h.table.second)
  have he := ho.capped_moment hp (t := 8) rfl h.table h.source
    (by decide) (G := 279) rfl (H := 372) rfl (by decide) (by decide)
    (by decide) hs (by omega) (i := 4) (by decide)
  exact ⟨S,hs.forward 40,he⟩

theorem weighted (hp : Bound (axis 0) P 9) :
    ∃ v, Value (center 0 P) (y K^3*(y K+MvPolynomial.C (-1))^3*center 0 Q) 33 40 4 v ∧
      Value (center 1 P) (y K^3*(y K+MvPolynomial.C 1)^3*center 1 Q) 33 40 4 (-v) := by
  let X := y K
  let D := X^3*(X-1)^3
  have hv : Vanishing P (D*Q) := by
    have ht := (((h.test hp (by decide : 6 ≤ 6)).plus
      ((h.test hp (by decide : 5 ≤ 6)).scale (-3))).plus
      ((h.test hp (by decide : 4 ≤ 6)).scale 3)).plus ((h.test hp (by decide : 3 ≤ 6)).scale (-1))
    convert ht using 1
    simp only [D,X,map_neg,map_ofNat,map_one]
    ring
  obtain ⟨S,hs,he⟩ := hv
  obtain ⟨g,U,V,u,hg,_,hn,h₀,hU,h₁,hv,h₂⟩ :=
    hs.at_root h.first h.monic h.degree h.one (by decide) (by decide) (by decide)
      (by decide : 4 < 40)
  have ho (t : K) (ht : t ≠ 1) : f.rootMultiplicity t = g.rootMultiplicity t := by
    rw [h₀,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) hg.ne_zero),
      rootMultiplicity_eq_zero (by simp [IsRoot,sub_ne_zero.mpr ht]),zero_add]
  have hu : (border U).rootMultiplicity 0 = 33 := by
    rw [h₁,order_pow hg.ne_zero,← ho 0 zero_ne_one,h.zero]
  have hv' := hU.select_power hu (by decide) (by decide)
    (i := 4) (by decide) (h.source.multiple D) (by
      intro t ht hpos
      rw [h₁,order_pow hg.ne_zero] at hpos ⊢
      have hh : t ≠ 1 := by rintro rfl;rw [rootMultiplicity_eq_zero hn] at hpos;omega
      have hl := h.simple t ht hh
      rw [← ho t hh]
      norm_num
      omega)
  rw [eq_neg_of_add_eq_zero_left (h₂.symm.trans he)] at hv
  rw [map_mul] at hv hv'
  have hd (s : K) : center s D = (X+MvPolynomial.C s)^3*(X+MvPolynomial.C s-1)^3 := by
    simp [center,D,X]
  rw [hd,map_zero,add_zero] at hv'
  rw [hd,map_one,add_sub_cancel_right,mul_comm ((_+_)^3) (X^3)] at hv
  rw [map_neg,map_one,← sub_eq_add_neg]
  exact ⟨_,hv',hv⟩

theorem unweighted (he : entry R 3 71 = 0) :
    ∃ v, Value (center 0 P) (center 0 Q) 33 40 3 v ∧
      Value (center 1 P) (center 1 Q) 33 40 3 (-v) :=
  (h.table.forward 40).opposing h.first h.monic h.degree h.zero h.one zero_ne_one
    h.simple (by decide) (by decide) (by decide) (by decide)
    h.source (by decide) (by decide) he

end Pair

end J2.Eleven372
