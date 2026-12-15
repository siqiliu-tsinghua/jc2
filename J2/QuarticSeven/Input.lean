module

public import J2.QuarticSeven.Moments
public import J2.Cover.Full
public import J2.Cover.Orbit
public import J2.Path.Crossing
public import J2.Sixfold.Shift

/-! # Restoring the original light root and recovering the adjacent edge -/

@[expose] public section
noncomputable section
namespace J2.QuarticSeven
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R U V W G H : Plane K} {z w v J : K} {i j p q : ℕ}

open Opposite

theorem endpoints (h : Branch P Q H z 60 3 5 50 10 7 1 20 6 7) :
    Rising P 3 1 3 1 2 ∧
    ∃ t : K, t ≠ 0 ∧ GD.unitLeading (col H) = X^3*(X-C t)^7 := by
  obtain ⟨L,_,ho,hz⟩ := h.positions
  have hh := h.corners ho hz
  rw [show (Sieve.Edge.mk 50 10 7 1 20 6 7).corners 3 5 = [(1,[7])] by decide +kernel] at hh
  simp only [List.mem_singleton,Prod.mk.injEq] at hh
  have hd : L.natDegree = 7 := by rw [← masses_total,hh.2]; rfl
  have hs := (h.segment ho).1
  rw [hh.1,hd] at hs
  constructor
  · obtain ⟨a,b,hc,ha,_⟩ := hs.previous h.minimal (by decide) (by decide)
    change Rising P 3 1 3 a b at ha
    obtain ⟨p,q,l,k⟩ := ha.segment hc h.minimal h.degrees
    have h₁ := k.width
    have h₂ := k.pos
    have h₃ := k.up'
    have h₄ := Nat.le_mul_of_pos_right a h₂
    have h₅ := Nat.le_mul_of_pos_left l h₃
    obtain rfl : a = 1 := by omega
    obtain rfl : l = 1 := by omega
    have h₆ := k.negative_data h.minimal h.degrees (by decide)
    obtain rfl : b = 2 := by simp only [Nat.mul_one,one_mul] at h₆; omega
    exact ha
  obtain ⟨t,ht,hm,_⟩ := Cover.orbit h
  refine ⟨t,ht,two_roots (GD.unit_monic h.col_ne) ht ?_ ?_ (hm t rfl)⟩
  · rw [GD.unit_degree h.col_ne,h.col_degree]
  rw [GD.unit_order h.col_ne,h.column_mass ho,hd]

omit [CharZero K] [IsAlgClosed K] in
theorem restore {a b t : K} (P : Plane K) :
    subst (x K) (shiftY 1 (-a)) (subst (x K) (shiftY 2 (-b))
      (center (-t) (OneForty.near 0 a b (center t P)))) = P := by
  simp only [center,OneForty.near,shiftY,subst_subst,map_add,map_mul,map_pow,subst_x,subst_y,
    subst_C,map_zero,map_neg]
  convert subst_id (K := K) P using 2
  ring_nf

theorem moments (h : Poles.Data 3 5 20 6 10 8 P Q R (X^3*(X-C z)^7) J)
    (hz : z ≠ 0) :
    ∃ G, (border G).eval 0 ≠ 0 ∧ Value P (G*Q) 9 384 47 0 ∧
      Value Q (G*P^2) 15 384 27 0 := by
  have ht := h.translate z
  rw [mul_comp,pow_comp,pow_comp,sub_comp,X_comp,C_comp,add_sub_cancel_right,mul_comm,
    ← sub_neg_eq_add,← map_neg] at ht
  have hr : ((X:K[X])^7*(X-C (-z))^3).rootMultiplicity 0 = 7 := by
    rw [rootMultiplicity_mul (mul_ne_zero (monic_X_pow 7).ne_zero
      (pow_ne_zero _ (X_sub_C_ne_zero _))),rootMultiplicity_eq_zero (p := (X-C (-z))^3)
      (by simp [IsRoot,hz])]
    rw [add_zero]
    simpa using (rootMultiplicity_X_sub_C_pow (0:K) 7)
  have hc := ht.at_zero hr (by decide)
  obtain ⟨U,V,path,_,t⟩ := hc.forced (by decide +kernel) (by decide : Nat.Coprime 14 5) rfl
  obtain ⟨a,b,rfl,rfl⟩ := Sixfold.quadratic path t (by decide)
  have hu := (ht.shear (by decide : 0 < 1) (by decide) a).shear
    (by decide : 0 < 2) (by decide) b
  have he (F : Plane K) : subst (x K) (shiftY 2 b) (subst (x K) (shiftY 1 a) F) =
      OneForty.near 0 a b F := by
    simp only [OneForty.near,shiftY,subst_subst,map_add,map_mul,map_pow,subst_x,subst_y,
      subst_C,map_zero]
    congr 2
    ring
  rw [he,he,he] at hu
  have hw : Seven _ _ _ (-z) J := ⟨hu,neg_ne_zero.mpr hz,t⟩
  obtain ⟨hm,hn⟩ := hw.opposite
  have hm' := (hm.shift (by decide) (by decide : 0 < 2) (-b)).shift
    (by decide) (by decide : 0 < 1) (-a)
  have hn' := (hn.shift (by decide) (by decide : 0 < 2) (-b)).shift
    (by decide) (by decide : 0 < 1) (-a)
  simp only [map_mul,map_pow,restore] at hm' hn'
  refine ⟨_,?_,hm',hn'⟩
  simp [center,shiftY,hz]

end J2.QuarticSeven
