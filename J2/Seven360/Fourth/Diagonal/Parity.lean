module

public import J2.Seven360.Fourth.Diagonal.Mirror

/-! # Three polynomial identities for the odd and even parts -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial
open scoped Classical

namespace Fourth
namespace Diagonal

open LogBlock

variable {K : Type*} [Field K] {P Q R H G A B D S L U V : K[X]} {m n i j d k : ℕ} {a b : K}


variable {O E Y Z : K[X]} {f g l c : K} {s t u v : Tr K 10}

structure Bounds (O E Y Z : K[X]) : Prop where
  odd : O.natDegree ≤ 2
  even : E.natDegree ≤ 3
  low : Y.natDegree ≤ 5
  high : Z.natDegree ≤ 5

structure Profile (a b c f g : K) (O E Y Z : K[X]) : Prop where
  unit : f ≠ 0
  bound : Bounds O E Y Z
  verified : ∃ s t u v, Constraints (ind K) (scalar a) (scalar b) (scalar c)
    s t u v (scalar f) (scalar g) (image 3 O) (image 3 E) (image 6 Y) (image 6 Z)

theorem Profile.first (h : Profile a b c f g O E Y Z) (hl : g = l*f) :
    (X+C (a+l^2))*O + C (b*f)*X^2 - C (2*l)*E = 0 := by
  obtain ⟨s,t,u,v,hh⟩ := h.verified
  have hm := hh.first (unit_scalar h.unit)
    (l := scalar l) (by rw [hl,scalar,map_mul,map_mul])
  have hd : (X+C (a+l^2)).natDegree ≤ 1 := by rw [natDegree_add_C,natDegree_X]
  obtain ⟨h₁,h₂,_,_⟩ := h.bound
  apply mirror (n := 10) (i := 3) (m := 4) (by compute_degree;omega) _ (by decide)
  rw [reflect_sub,reflect_add,show 4 = 1+3 from rfl,reflect_mul _ _ hd (by omega : O.natDegree ≤ 3),
    reflect_one,reflect_C_mul_X_pow,reflect_C_mul,show 1+3 = 3+1 from rfl,extend h₂,
    revAt_le (by decide : 2 ≤ 4)]
  norm_num only [map_sub,map_mul,map_add,map_pow,map_ofNat,map_one,Nat.reduceSub]
  unfold ind scalar image at hm
  linear_combination hm

theorem Profile.second (h : Profile a b c f g O E Y Z) (hl : g = l*f) :
    C f*Z-E*O-C l*(C f*Y-O*O) = 0 := by
  obtain ⟨s,t,u,v,hh⟩ := h.verified
  have hm := hh.second (unit_scalar h.unit)
    (l := scalar l) (by rw [hl,scalar,map_mul,map_mul])
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h.bound
  have ho : O.natDegree ≤ 3 := by omega
  apply mirror (n := 10) (i := 3) (m := 6) (by compute_degree;omega) _ (by decide)
  rw [reflect_sub,reflect_sub,reflect_C_mul,reflect_C_mul,reflect_sub,reflect_C_mul,
    show 6 = 3+3 from rfl,reflect_mul _ _ h₂ ho,reflect_mul _ _ ho ho]
  simp only [map_sub,map_mul]
  unfold ind scalar image at hm
  linear_combination hm

theorem Profile.final (h : Profile a b c f g O E Y Z) (hg : g = 0) (ho : O = 0) :
    ((X+C a)*Y*C f + C (c*f^2)*X^4-E*E).natDegree ≤ 0 := by
  obtain ⟨s,t,u,v,hh⟩ := h.verified
  obtain ⟨_,h₂,h₃,_⟩ := h.bound
  rw [show image 6 Y = ind K*image 5 Y by
    rw [image,show 6 = 5+1 from rfl,extend h₃,map_mul]] at hh
  have hm := hh.final (unit_scalar h.unit) (by simp [scalar,hg]) (by simp [image,ho])
  have hd : (X+C a).natDegree ≤ 1 := by simp
  apply constant_mirror (n := 10) (i := 4) (m := 6) (by compute_degree;omega) _ (by decide)
  rw [reflect_sub,reflect_add,mul_comm _ (C f),reflect_C_mul,reflect_C_mul_X_pow,
    show 6 = 1+5 from rfl,reflect_mul _ _ hd h₃,reflect_one,
    show 1+5 = 3+3 from rfl,reflect_mul _ _ h₂ h₂,revAt_le (by decide : 4 ≤ 6)]
  norm_num only [map_sub,map_add,map_mul,map_one,map_pow,Nat.reduceSub]
  unfold ind scalar image at hm
  linear_combination hm

end Diagonal

end Fourth

end J2.Seven360
