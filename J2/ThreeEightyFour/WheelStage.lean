module

public import J2.ThreeEightyFour.WheelStart
import J2.ThreeEightyFour.TwentyFour
import J2.Sixfold.Shift
import J2.Poles.NestedSplit
import J2.Residue.ReadZoom
import J2.Residue.ScaleZero
import J2.Cover.Recover

/-! # The child of slope 5/4 and its eighth weighted residue -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Wheel
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G : Plane K} {z w a b J v : K} {f L : K[X]} {i j n : ℕ}

structure Stage (P Q : Plane K) (f L : K[X]) (J : K) : Prop extends
    Face 3 4 6 7 18 P Q f J where
  orbit : Orbits f L 4 6
  masses : Opposite.masses L = [3]
  gridP : Grid P 5 4 (-270)
  gridQ : Grid Q 5 4 (-360)
  heightP : Bound (dir (-1) 5) P 270
  heightQ : Bound (dir (-1) 5) Q 360
  moment : AtIndex P (y K*Q) 54 512 8 0

omit [CharZero K] [IsAlgClosed K] in
theorem in_grid {m : ℕ} (hp : Bound (inward 5 4) P (-((5:ℤ)*m))) (a : K) :
    Grid (MvPolynomial.C a*focus 5 4 m P) 5 4 (-((5:ℤ)*m)) := by
  have hg : Grid (focus 5 4 m P) 5 4 (-((5:ℤ)*m)) := by
    simpa only [focus,centerFace,map_zero,add_zero,subst_id,AlgHom.id_apply,
      Nat.mul_zero,mul_zero,zero_sub,mul_one] using!
        (grid_one P).zero_child (a := 5) (b := 4) hp
  simpa using (grid_C a 5 4).mul hg

omit [CharZero K] in
theorem Parent.moment (h : Parent i P Q f J z)
    (path : Shifts 3 4 3 18 (center z P) (center z Q) U V)
    (t : Tie U V 3 4 18 5 4) (ha : a ≠ 0) (b : K) :
    AtIndex (MvPolynomial.C a*focus 5 4 54 U)
      (y K*(MvPolynomial.C b*focus 5 4 72 V)) 54 512 8 0 := by
  obtain ⟨α,rfl,rfl⟩ := Sixfold.linear path t (by decide)
  have ht := (h.response (Twins.weight_bound z α)).shift (by decide) (by decide : 0 < 1) α
  have hh : subst (x K) (shiftY 1 α) (center z (Twins.weight z α)) = y K := by
    simp [Twins.weight,center,shiftY]
  rw [map_mul,map_mul,hh] at ht
  rw [mul_left_comm]
  refine AtIndex.scale_zero (ht.zoom_to (by decide) t.ap t.bp t.first
    (n := 365) ?_ (by decide) (by decide)) ha b
  rw [map_mul,zoom_eq (m := 360) t.second,show 365 = 5+360 by decide,pow_add,
    show zoom 5 4 (y K) = x K^5*y K by simp [zoom]]
  unfold focus
  change x K^5*y K*(x K^360*_) = x K^5*x K^360*(y K*_)
  exact mul_mul_mul_comm _ _ _ _

theorem Parent.descend (h : Parent i P Q f J z) :
    ∃ (U V : Plane K) (F L : K[X]) (d : K), Stage U V F L d := by
  have hp : Cluster.Parent (center z P) 3 24 6 :=
    Cluster.index (D := 24) (l := [6]) h.monic.ne_zero (by decide : 0 < 3)
      one_ne_zero z (by rw [border_center,h.first,pow_comp,map_one,one_mul])
      (by simp only [List.mem_singleton];rintro _ rfl; exact ⟨0,h.small⟩)
  obtain ⟨U,V,H,a,b,d,e,L,path,c,t,u,sp,ho,hm⟩ := h.index.choices h.large
    (h.toFace.chart h.large (by decide)) hp (by decide +kernel)
  have hh : (live 3 4 24 3 6 0 1 18).filter (compatible 3 4 24 i) = [⟨5,4,6,7,6,[3]⟩] := by
    rcases h.choices with rfl|rfl <;> decide +kernel
  rw [hh,List.mem_singleton,Choice.mk.injEq] at hm
  obtain ⟨rfl,rfl,rfl,rfl,h₀,hl⟩ := hm
  rw [h₀] at ho
  obtain ⟨α,β,J',hα,_,hf⟩ := normalized_child c t u sp
  exact ⟨_,_,_,_,_,hf,ho,hl,in_grid t.first α,in_grid t.second β,
    (Cluster.top t.first t.bp c.first.ne).bound.C_mul α,
    (Cluster.top t.second t.bp c.second.ne).bound.C_mul β,h.moment path t hα β⟩

theorem Stage.factor (h : Stage P Q f L J) :
    ∃ z : K, z ≠ 0 ∧ f.rootMultiplicity z = 3 ∧ f = X^6*(X^4-C (z^4))^3 ∧
      ∀ t : K, t ≠ 0 → 0 < f.rootMultiplicity t → t^4 = z^4 := by
  obtain ⟨z,hz,h₁,hs⟩ := h.orbit.one_class h.masses
  have hm : L.Monic := by
    have hh := h.monic
    rw [Monic,h.orbit.split,leadingCoeff_mul,(monic_X_pow _).leadingCoeff,
      one_mul,leadingCoeff_expand h.orbit.pp] at hh
    exact hh
  have he : L = (X-C (z^4))^3 := eq_of_monic_of_dvd_of_natDegree_le
    ((monic_X_sub_C _).pow 3) hm
    (by rw [h.orbit.order hz] at h₁; rw [← h₁]; exact pow_rootMultiplicity_dvd _ _) (by
      rw [← Opposite.masses_total,h.masses,natDegree_pow,natDegree_X_sub_C];decide)
  exact ⟨z,hz,h₁,by rw [h.orbit.split,he,map_pow,map_sub,expand_X,expand_C],hs⟩

end J2.ThreeEightyFour.Wheel
