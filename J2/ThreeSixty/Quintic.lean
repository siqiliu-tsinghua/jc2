module

public import J2.ThreeSixty.QuinticCert
public import J2.GD.JetNonzero
public import J2.Path.GroupOrbit
public import J2.RatioMoment.Table
public import J2.RatioMoment.Heavy
public import J2.Poles.Angle
public import J2.Cover.Full
public import J2.Path.Apply

/-! # Two quintuple points at slope 7/2 on the double cover -/

@[expose] public section
noncomputable section
namespace J2.ThreeSixty
open Polynomial Residue Poles
open scoped Classical

namespace QuinticCert
open Check

variable {K : Type*} [Field K] {f : K[X]}

def point (f : K[X]) : ℕ → K
  | 2 => f.coeff 1
  | 3 => f.coeff 2
  | 5 => f.coeff 3
  | 7 => f.coeff 4
  | 11 => f.coeff 5
  | 13 => f.coeff 6
  | 17 => f.coeff 7
  | _ => 0

theorem value_label (hf : f.coeff 0 = 1) (hd : f.natDegree = 7) (j : ℕ) :
    value (point f) (label j) = f.coeff j := by
  match j with
  | 0 => rw [label,value_one,hf]
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rw [label,value_prime _ (by decide)]; rfl
  | j+8 =>
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    rfl

theorem test : GD.JetNonzero 31 4 3 7 10 1 3 :=
  GD.JetNonzero.of_test (by decide) (by decide) (by decide) (by decide)
    (fun F hf hd => ⟨point F,value_label hf hd⟩) rfl rfl four_test unit_test exclude

theorem pole [CharZero K] [IsAlgClosed K] {A B W : K[X]} {u J : K}
    (h : EndForm 3 4 5 2 A B u J) (hn : J ≠ 0)
    (hd : W.degree < 15) (hr : W.coeff 14 = 0) (ht : A ∣ B-W) : False := by
  obtain ⟨f,g,hh⟩ := h.compress hn (by decide) (by decide) (by decide) (q := 17) rfl
  obtain ⟨l,hl,hl'⟩ := GD.jet_truncate 1 hh.rp (by decide : 0 < 3+1) hh.jet.base
  have hv := hh.jet_nonzero (m := 7) (n := 10) (by decide) (by decide) rfl (by decide)
    (by decide) (by decide : Nat.Prime 31) (by decide) (by decide) (by decide) hl hl' test
  exact hv (hh.missing (p := 1) (j := 1) (d := 3) (w := 0) (by decide) (by decide)
    (by decide) rfl rfl hd hr (by simpa using ht) hl)

end QuinticCert

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R : Plane K} {z J : K} {f : K[X]}

theorem quintic (g : Routed P Q H z 3 4 72 18 72 18 9 2 18 7 5 ⟨72,18,[]⟩) : False := by
  obtain ⟨⟨x,hx⟩,hl,hc⟩ := g.toBranch.group_orbit (l := 2) (by decide)
    (by decide) (by decide +kernel)
  obtain ⟨U,V,R,J,h,_,_⟩ := Cover.full g.toBranch (γ := 11) rfl rfl
  have hr := RatioMoment.of_table h.table (by decide) (by decide) h.source (by decide)
    (E' := 540) rfl (F' := 720) rfl (by decide) (by decide : 0 < 1) 1
  have hq := RatioMoment.quiet_group h.toFace hr hl (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide : Nat.Coprime 7 2) rfl hc
    (i := 21) (N := 180) (by decide) (by decide) (by decide) (by decide +kernel) 21 le_rfl
  rw [pow_one,pow_one] at hq
  have ho : (border U).rootMultiplicity x = 15 := by
    rw [h.first,order_pow h.monic.ne_zero,hx]
  have hv := hq.at_order h.table.monic.border_monic ho (by decide) 0
  rw [pow_zero,one_mul] at hv
  obtain ⟨G,hG,_⟩ := order_factor h.monic.ne_zero x
  rw [hx] at hG
  obtain ⟨A,B,T,ha,hd,h₀,ht⟩ := (h.toFace.chart hx (by decide)).contribution h.first
    h.second (h.centered x) (by decide +kernel) (by decide : Nat.Coprime 7 2) rfl
    (d := 1) rfl (by decide) rfl (by decide) hG hv
  exact QuinticCert.pole ha (by norm_num [h.jn]) hd (by simpa using h₀) ht

end J2.ThreeSixty
