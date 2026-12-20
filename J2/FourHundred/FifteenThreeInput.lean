module

public import J2.FourHundred.FifteenThreeSplit
public import J2.Opposite.Count
public import J2.RationalMinors.PowerCrossing
import J2.RationalMinors.Fractional
public import J2.FourHundred.Table

/-! # The scaled Keller pair and the switched minor table on track 23 -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.FifteenThree
open Polynomial Residue Poles Minors Cluster

variable {K : Type*} [Field K] {M : ℕ → K[X]} {h i j m k : ℕ}
    {P Q H R S U V B G : Plane K} {z J a b v : K} {f : K[X]}

structure Setup (P Q U V : Plane K) (f : K[X]) (J : K) : Prop
    extends Face 3 5 20 3 20 U V f J where
  leftB : Bound (J2.mixed 4 1) P (↑(3*20:ℕ))
  rightB : Bound (J2.mixed 4 1) Q (↑(5*20:ℕ))
  leftU : U = reindex (J2.mixed 4 1) (↑(3*20:ℕ)) 1 P
  rightV : V = reindex (J2.mixed 4 1) (↑(5*20:ℕ)) 1 Q
  kell : Keller P Q
  firstTop : Top (axis 1) P ↑(60:ℕ)
  firstTotal : Bound (dir 1 1) P ↑(180+60:ℕ)
  firstNe : slice P 60 ≠ 0
  firstDeg : (slice P 60).natDegree = 180
  firstOrd : (slice P 60).rootMultiplicity 0 = 180
  height : Bound (axis 1) Q ↑(100:ℕ)
  total : Bound (dir 1 1) Q ↑(300+100:ℕ)
  ne : slice Q 100 ≠ 0
  deg : (slice Q 100).natDegree = 300
  ord : (slice Q 100).rootMultiplicity 0 = 300

variable [CharZero K]

theorem input (g : Routed P Q H z 3 5 60 20 60 20 4 1 20 3 15 ⟨60,20,[]⟩) :
    ∃ P' Q' U V J, Setup P' Q' U V (GD.unitLeading (col H)) J := by
  obtain ⟨a,b,J,ha,hb,h⟩ := Cover.face_coordinates g.toBranch
  obtain ⟨T,t⟩ := g.centered.toNormal.horizontal_data
  obtain ⟨hn,hd,ho⟩ := t.right_orders
  obtain ⟨hn',hd',ho'⟩ := t.top_orders
  refine ⟨MvPolynomial.C a*P,MvPolynomial.C b*Q,_,_,J,h,
    g.leading_left.bound.C_mul a,g.leading_right.bound.C_mul b,
    (reindex_C_mul ..).symm,(reindex_C_mul ..).symm,?_,
    (t.minimal.horizontal t.left).C_mul ha,(total_bound g.degrees.left).C_mul a,?_,?_,?_,
    (t.minimal.horizontal_right t.right).bound.C_mul b,
    (total_bound g.degrees.right).C_mul b,?_,?_,?_⟩
  · obtain ⟨v,hv,hj⟩ := g.minimal.keller
    exact ⟨a*(b*v),mul_ne_zero ha (mul_ne_zero hb hv),
      by rw [jac_C_mul_left,jac_C_mul_right,hj,map_mul,map_mul]⟩
  · rw [slice_scale]
    exact mul_ne_zero (C_ne_zero.mpr ha) hn'
  · rw [slice_scale,natDegree_mul (C_ne_zero.mpr ha) hn',natDegree_C,zero_add]
    exact hd'
  · rw [slice_scale,rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr ha) hn'),
      rootMultiplicity_C,zero_add,ho',t.order_zero g.centered]
    rfl
  · rw [slice_scale]
    exact mul_ne_zero (C_ne_zero.mpr hb) hn
  · rw [slice_scale,natDegree_mul (C_ne_zero.mpr hb) hn,natDegree_C,zero_add]
    exact hd
  · rw [slice_scale,rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hb) hn),
      rootMultiplicity_C,zero_add,ho,t.order_zero g.centered]
    rfl

theorem Setup.table [IsAlgClosed K] (s : Setup P Q U V f J) :
    ∃ B M, Minors.Table V (U^2) B 100 512 5 M ∧
      RationalMinors.Cap 100 300 4 20 512 5 M := by
  have hu : (slice V 100).eval 0 = 1 := by
    rw [slice_border,s.second,←show (f^5).natDegree = 100 by rw [natDegree_pow,s.degree],
      coeff_natDegree]
    exact (s.monic.pow 5).leadingCoeff
  have hy : Bound (axis 1) V (↑(100:ℕ)) := by
    rw [s.rightV]
    exact reindex_y _ s.height
  obtain ⟨B,L,t,hb⟩ := RationalMinors.local_table hy (by decide : 0 < 100) hu
    (U^2) (N:=512) (by decide) 5
  have hcap : RationalMinors.Cap 100 300 4 20 512 5 L := by
    have hw : J2.mixed 4 1 = dir (-1) 4 := by funext i; fin_cases i <;> simp
    have hv := s.rightB
    have hp := s.leftB
    have hh : Bound (J2.mixed 4 1) (P^2) ↑(2*(3*20):ℕ) := by
      rw [Nat.cast_mul]
      exact hp.pow 2
    have he : U^2 = reindex (J2.mixed 4 1) ↑(2*(3*20):ℕ) 1 (P^2) := by
      rw [s.leftU,Nat.cast_mul 2,hp.reindex_pow]
    rw [s.rightV,he] at t
    rw [s.rightV] at hb hu
    rw [hw] at t hv hh hb hu
    intro h i n
    exact RationalMinors.cap_single (v:=1) (u:=4) (p:=100) (q:=120) (k:=300) (e:=20)
      (by decide) ⟨Q,P,1,2,s.kell.swap,by decide,(pow_one _).symm,rfl⟩ s.height
      (by decide) hv hh hu s.ne s.deg (by decide) s.total s.ord rfl t hb
  exact ⟨_,_,t,hcap⟩

end J2.FourHundred.FifteenThree
