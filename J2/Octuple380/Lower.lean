module

public import J2.Octuple380.Focus

/-! # The odd shifts and the terminal octuple points -/

@[expose] public section
noncomputable section
namespace J2.Octuple380
open Residue Poles
open scoped Classical

open IntegralAxis TwoRoots IntegralThree MvPolynomial
variable {K : Type*} [Field K] {P Q H U V F G T W S : Plane K}
    {f g A B R : Polynomial K} {z a b c d u v w J : K} {i j m n k e l : ℕ}

variable [CharZero K] [IsAlgClosed K]

theorem lower (H : Upper 57 95 1 5 P Q f g J)
    (ha : Grid P 1 2 57) (hb : Grid Q 1 2 95) (hc : Focus P A)
    (hl : 1 ≤ l) (h : Level (dir 1 l) P 57) :
    ∃ U V, Upper 57 95 1 5 U V f g J ∧ Grid U 1 2 57 ∧ Grid V 1 2 95 ∧ Focus U A ∧
      Level (dir 1 1) U 57 ∧ Level (dir 1 1) V 95 := by
  induction l,hl using Nat.le_induction generalizing P Q with
  | base =>
    refine ⟨_,_,H,ha,hb,hc,h,H.outer.1.bound_at H.mp H.lp H.vertex ?_ h⟩
    exact fun hz => H.gn (by rw [← H.second,hz,map_zero])
  | succ k hk ih =>
    obtain ⟨a,h₁⟩ := H.pure (by simp) (by rw [dir_zero,dir_one]; omega) h
    obtain ⟨h₂,h₃⟩ := h₁.translate h (by simp) (n := k+1) (by simp)
    have hm := fun hn => aligned (p := 2) ha h₁ hn H.mp (by decide)
    have gs := H.shift (by omega : 0 < k+1) a
    have aux {W : Plane K} {m : ℤ} (hW : Grid W 1 2 m) :
        Grid (subst (x K) (shiftY (k+1) a) W) 1 2 m := by
      by_cases hn : a = 0
      · simpa [hn,shiftY] using hW
      exact hW.shift (hm hn) a
    refine ih gs (aux ha) (aux hb) (hc.shift (by omega) hm)
      (advance h₂ h₃ H.mp (by simp) rfl (by simp) ?_)
    intro a b h₄ h₅ h₆
    apply gs.pure _ _ h₆
    · simp [blend]; omega
    · simp only [blend,dir_zero,dir_one,Nat.cast_one,Nat.cast_add]
      have hk' : (1:ℤ) ≤ k := by omega
      nlinarith

structure Ready (P Q : Plane K) (a b c J : K) (f : Polynomial K) : Prop where
  jn : J ≠ 0
  source : localJac 57 95 P Q = C J*x K^147
  first : Bound (dir 1 1) P 57
  second : Bound (dir 1 1) Q 95
  gridP : Grid P 1 2 57
  gridQ : Grid Q 1 2 95
  position : Focus P f
  point : a ≠ 0
  last : Tie (OneForty.near a b c P) (OneForty.near a b c Q) 3 5 8 7 3

theorem ready (h : Input P Q H z) :
    ∃ (U V : Plane K) (a b c J p q r : K), p ≠ 0 ∧ q ≠ 0 ∧ r ≠ 0 ∧
      Ready U V a b c J (Polynomial.C p*(Polynomial.C q*Polynomial.X^3+Polynomial.C r*Polynomial.X)^3) := by
  obtain ⟨α,β,J,hα,_,ht⟩ := Cover.face_coordinates h
  obtain ⟨ha,hb⟩ := Cover.positive_zero h
  have hz : (GD.unitLeading (col H)).rootMultiplicity 0 < 19 := by omega
  obtain ⟨p,q,r,hp,hq,hr,hc⟩ := central h
  have hf := focus h.leading_left.bound (sides h).1.bound α
  rw [hc,← mul_assoc,← map_mul] at hf
  have hl := (Cover.level (u := 7) (v := 2) (D := 19) (B := 19) (γ := 9) rfl rfl h.degrees.left h.leading_left.bound).C_mul α
  obtain ⟨U,V,hh,h₁,h₂,h₃,hu,hv⟩ := Octuple380.lower (upper ht (by decide) ha hz (by decide))
    (IntegralAxis.grid (p := 2) h.leading_left.bound (by decide) α)
    (IntegralAxis.grid (p := 2) h.leading_right.bound (by decide) β) hf (by decide) hl
  have hf' : Face 3 5 19 5 19 U V (GD.unitLeading (col H)) J :=
    ⟨ht.left,ht.right,ht.coprime,ht.dp,ht.bound,ht.monic,ht.degree,ht.clock,hh.first,
      hh.second,ht.jn,by simpa only [mul_one,add_mul] using hh.equation⟩
  obtain ⟨a,hn,ho,_⟩ := Cover.orbit h
  obtain ⟨_,_,path,_,tie⟩ := (hf'.chart (ho a rfl) (by decide)).forced
    (by decide +kernel) (by decide : Nat.Coprime 7 3) (by decide)
  obtain ⟨b,c,rfl,rfl⟩ := Sixfold.quadratic path tie (by decide)
  have he (S : Plane K) : OneForty.near 0 b c (center a S) = OneForty.near a b c S := by
    simp only [OneForty.near,center,subst_subst,map_add,subst_x,subst_y,subst_C,map_zero]
    congr 2
    ring
  rw [he,he] at tie
  refine ⟨_,_,a,b,c,J,_,_,_,mul_ne_zero hα hp,hq,hr,ht.jn,?_,?_,?_,h₁,h₂,h₃,hn,tie⟩
  · exact hf'.equation
  · simpa [Level] using hu
  · simpa [Level] using hv

end J2.Octuple380
