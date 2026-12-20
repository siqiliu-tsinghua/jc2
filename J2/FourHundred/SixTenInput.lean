module

public import J2.FourHundred.SixTenLocal
public import J2.RationalMinors.PowerCrossing
import J2.RationalMinors.Fractional
public import J2.FourHundred.Table

/-! # The scaled Keller pair and the translated minor table on track 28 -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.SixTen
open Polynomial Residue Poles Minors

variable {K : Type*} [Field K] {M : ℕ → K[X]} {h i j m k : ℕ}
    {P Q H R S U V B G : Plane K} {z J a b v : K} {f : K[X]}

structure Setup (P Q U V : Plane K) (f : K[X]) (J : K) : Prop
    extends Face 3 5 10 4 15 U V f J where
  leftB : Bound (J2.mixed 5 1) P (↑(3*10:ℕ))
  rightB : Bound (J2.mixed 5 1) Q (↑(5*10:ℕ))
  leftU : U = reindex (J2.mixed 5 1) (↑(3*10:ℕ)) 1 P
  rightV : V = reindex (J2.mixed 5 1) (↑(5*10:ℕ)) 1 Q
  kell : Keller P Q
  height : Bound (axis 1) Q ↑(75:ℕ)
  total : Bound (dir 1 1) Q ↑(325+75:ℕ)
  ne : slice Q 75 ≠ 0
  deg : (slice Q 75).natDegree = 325
  ord : (slice Q 75).rootMultiplicity 0 = 325

variable [CharZero K]

theorem input (g : Routed P Q H z 3 5 65 15 65 15 5 1 10 4 12 ⟨65,5,[]⟩) :
    ∃ P' Q' U V J, Setup P' Q' U V (GD.unitLeading (col H)) J := by
  obtain ⟨a,b,J,ha,hb,h⟩ := Cover.face_coordinates g.toBranch
  obtain ⟨T,t⟩ := g.centered.toNormal.horizontal_data
  obtain ⟨hn,hd,ho⟩ := t.right_orders
  refine ⟨MvPolynomial.C a*P,MvPolynomial.C b*Q,_,_,J,h,
    g.leading_left.bound.C_mul a,g.leading_right.bound.C_mul b,
    (reindex_C_mul ..).symm,(reindex_C_mul ..).symm,?_,
    (t.minimal.horizontal_right t.right).bound.C_mul b,
    (total_bound g.degrees.right).C_mul b,?_,?_,?_⟩
  · obtain ⟨v,hv,hj⟩ := g.minimal.keller
    exact ⟨a*(b*v),mul_ne_zero ha (mul_ne_zero hb hv),
      by rw [jac_C_mul_left,jac_C_mul_right,hj,map_mul,map_mul]⟩
  · rw [slice_scale]
    exact mul_ne_zero (C_ne_zero.mpr hb) hn
  · rw [slice_scale,natDegree_mul (C_ne_zero.mpr hb) hn,natDegree_C,zero_add]
    exact hd
  · rw [slice_scale,rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hb) hn),
      rootMultiplicity_C,zero_add,ho,t.order_zero g.centered]
    rfl

theorem Setup.table [IsAlgClosed K] (s : Setup P Q U V f J) (z : K) :
    ∃ B M, Minors.Table (center z V) (center z U^2) B 75 512 6 M ∧
      RationalMinors.Cap 75 325 5 10 512 6 M := by
  have hu : (slice V 75).eval 0 = 1 := by
    rw [slice_border,s.second,←show (f^5).natDegree = 75 by rw [natDegree_pow,s.degree],
      coeff_natDegree]
    exact (s.monic.pow 5).leadingCoeff
  have hy : Bound (axis 1) V (↑(75:ℕ)) := by
    rw [s.rightV]
    exact reindex_y _ s.height
  obtain ⟨B,L,t,hb⟩ := RationalMinors.local_table hy (by decide : 0 < 75) hu
    (U^2) (N:=512) (by decide) 6
  have hcap : RationalMinors.Cap 75 325 5 10 512 6 L := by
    have hw : J2.mixed 5 1 = dir (-1) 5 := by funext i; fin_cases i <;> simp
    have hv := s.rightB
    have hp := s.leftB
    have hh : Bound (J2.mixed 5 1) (P^2) ↑(2*(3*10):ℕ) := by
      rw [Nat.cast_mul]
      exact hp.pow 2
    have he : U^2 = reindex (J2.mixed 5 1) ↑(2*(3*10):ℕ) 1 (P^2) := by
      rw [s.leftU,Nat.cast_mul 2,hp.reindex_pow]
    rw [s.rightV,he] at t
    rw [s.rightV] at hb hu
    rw [hw] at t hv hh hb hu
    intro h i n
    exact RationalMinors.cap_single (v:=1) (u:=5) (p:=50) (q:=60) (k:=325) (e:=10)
      (by decide) ⟨Q,P,1,2,s.kell.swap,by decide,(pow_one _).symm,rfl⟩ s.height
      (by decide) hv hh hu s.ne s.deg (by decide) s.total s.ord rfl t hb
  have t' := t.centered (by decide) z
  have tc := t'
  rw [map_pow] at tc
  refine ⟨_,_,tc,?_⟩
  intro h i n
  exact RationalMinors.Cap.centered hcap t t' (by decide)

end J2.FourHundred.SixTen
