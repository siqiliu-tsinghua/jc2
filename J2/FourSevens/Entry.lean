module

public import J2.Seven.Entry
public import J2.Poles.Angle
public import J2.Residue.WeightedChild

/-! # The fourth residue coefficient at a sevenfold point with a unit weight -/

@[expose] public section
noncomputable section
namespace J2.FourSevens
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V G R H : Plane K} {z w v J : K} {f g L : K[X]} {i j q : ℕ}

open scoped Classical

omit [IsAlgClosed K] in
theorem seven_top (hw : Piece P (x K^21*(G*Q)) U (zoom 1 2 V) 14 32)
    (hp : (border P).natDegree = 14) (hq : (border Q).natDegree = 21)
    (hj : localJac 2 3 P Q = MvPolynomial.C J) (hn : J ≠ 0)
    (hb : border G = C z) (hz : z ≠ 0) : entry V 4 13 ≠ 0 := by
  intro hr
  obtain ⟨r,c,_,hd,hc,hdiv⟩ := hw.lead (by decide : 21 < 32) hp (by
    intro hh; rw [hh,natDegree_zero] at hp; contradiction)
    (show x K^21*(G*Q)-P*0 = x K^21*(G*Q) by ring)
  have hv : (border (G*Q)).natDegree = 21 := by rw [map_mul,hb,natDegree_C_mul hz,hq]
  apply NinetyNine.Eight.no_short (m := 7) (by decide) (by decide) hp hv (mul_ne_zero hz hn)
    _ (Seven.small_degree hd hc hr) hdiv
  have he := congrArg border hj
  rw [border_localJac,border_C] at he
  norm_num at he
  rw [map_mul,hb,derivative_mul,derivative_C,map_mul]
  linear_combination C z*he

theorem seven (hc : Chart P Q 2 3 4 3 7) (hg : (border G).eval 0 ≠ 0)
    (hw : Value P (G*Q) 14 32 4 v) : v ≠ 0 := by
  obtain ⟨B,V,hp,hb,hv⟩ := hw
  obtain ⟨J,hn,hj⟩ := hc.equation
  have t := HundredEight.seven_chart hc
  have hw := hp.zoom (by decide) hb (by decide : 0 < 1) (by decide : 0 < 2) t.first
    (by decide : 1*(2*7)+32 ≤ 2*32)
  have hq := t.second
  rw [← Nat.cast_mul] at hq
  rw [map_mul,zoom_eq hq,mul_left_comm] at hw
  have he := inward_source t.first t.second hj
  have hd := NinetyNine.degree_at_slope (by decide : 0 < 2) hc.first (by simpa using t.first)
  have hd' := NinetyNine.degree_at_slope (by decide : 0 < 2) hc.second (by simpa using t.second)
  norm_num at hw he hd hd'
  rw [← map_mul MvPolynomial.C] at he
  rw [← hv]
  exact seven_top hw hd hd' he (mul_ne_zero (by norm_num) hn)
    (zoom_border (by decide) (by decide) _) hg

theorem early (hc : Chart P Q 2 3 4 3 7)
    (hw : Value P (G*Q) 14 32 i v) (hi : i < 4) : v = 0 := by
  have t := HundredEight.seven_chart hc
  exact hw.early (by decide) t.ap t.bp t.first (n := 3*7)
    (((nonpos G 1 2).mul t.second).mono (by decide)) (by omega) (by decide)

end J2.FourSevens
