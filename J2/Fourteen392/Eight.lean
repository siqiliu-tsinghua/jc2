module

public import J2.Fourteen392.Four
public import J2.ThreeSixty.Quintic

/-! # Detecting the unique quintuple child of an eightfold point -/

@[expose] public section
noncomputable section
namespace J2.Fourteen392
open Polynomial Residue Poles Cluster CommonRow
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V G W R H : Plane K} {f L A B : K[X]} {a b z w J v t : K} {i j k l n m : ℕ}

theorem five : Orbit360.Detects K 5 2 1 := by
  intro A B R J h hn hr he hd
  rw [pow_one,pow_one] at hd
  exact ThreeSixty.QuinticCert.pole h hn hr he hd

theorem isolate_five (hc : Chart (center 0 P) (center 0 Q) 3 4 34 17 5)
    (hs : Source P Q (3*34) (4*34) (↑(17:ℕ)))
    (hm : f.Monic) (hd : f.natDegree = 8) (hα : a ≠ 0)
    (hA : border P = C a*f^3) (ho : f.rootMultiplicity 0 = 5)
    (hL : Orbits f L 3 5)
    (hv : AtIndex P (G*Q^1) 24 256 39 v) :
    v = 0 ↔ (border G).eval 0 = 0 := by
  obtain ⟨B,R,hb,hr⟩ := hv
  have he := hb.border_of_degree (by decide) (hm.pow 3) (by rw [natDegree_pow,hd]) hα hA
  have hx : PowerSource P (G*Q^1) 102 136 17 := ⟨Q,136,1,dvd_mul_left _ _,rfl,hs⟩
  have hu := hb.select_power (i := 39) (show (border B).rootMultiplicity 0 = 15 by
    rw [he,order_pow hm.ne_zero,ho]) (by decide) (by decide) (by decide) hx (by
      intro w hw _
      have := hL.total
      have hh := order_le_degree L (w^3)
      rw [he,order_pow hm.ne_zero,hL.order hw]
      norm_num
      omega)
  rw [hr,map_mul,map_pow] at hu
  have ht := Orbit360.detect (G := center 0 G) (i := 39) (N := 256) (v := v)
    five hc (by decide) (by decide +kernel)
    (a := 13) (by decide) rfl (d := 3) rfl (by decide) rfl (by decide)
    (by rw [pow_one]; exact hu)
  rwa [border_center,eval_comp,eval_add,eval_X,eval_C,zero_add] at ht

theorem Column.eight (h : Column 91 P Q f J) (hz : f.rootMultiplicity z = 8)
    (hv : Value (center z P) (G*(center z Q)^1) 24 1024 16 v) :
    v = 0 ↔ (border G).eval 0 = 0 := by
  obtain ⟨U,V,H,a,b,d,e,L,path,g,t,c,s,ho,hl⟩ :=
    h.index.choices hz (h.chart hz (by decide)) (h.parent z) (by decide +kernel)
  have ht : (live 3 4 14 6 2 0 1 8).filter (compatible 3 4 14 91) =
      [⟨1,3,34,17,5,[1]⟩] := by decide +kernel
  rw [ht,List.mem_singleton,Choice.mk.injEq] at hl
  obtain ⟨rfl,rfl,rfl,rfl,hw,_⟩ := hl
  obtain ⟨W,hv,hW⟩ := DoubleSix.carry hv (by decide) path
  have hg : Bound (inward 1 3) W (-((↑(1:ℕ):ℤ)*↑(0:ℕ))) := by simpa using nonpos W 1 3
  have hu := (hv.next_weight (j := 39) (M := 256) (u := 0) (F := 0) (by decide)
    t.ap t.bp t.first t.second hg rfl (by decide)).1
  obtain ⟨hm,hd,⟨α,hα,hA⟩,_⟩ := s.normalized t
  rw [hw] at ho
  have hc := isolate_five (P := focus 1 3 (3*8) U) (Q := focus 1 3 (4*8) V)
    (G := focus 1 3 0 W) (Orbit360.to_focus (g.child t c s 0 hw (by decide)))
    (g.focus_source t c) hm hd hα hA ((GD.unit_order (s.col_ne t.bp) 0).trans hw) ho hu
  have h₀ : border (focus 1 3 0 W) = C ((border W).eval 0) := by
    simpa only [initialCol,focus,center,map_zero,add_zero,subst_id,AlgHom.id_apply] using
      (initial_unit (z := 0) W t.ap t.bp)
  rw [hc,h₀,eval_C,hW]

end J2.Fourteen392
