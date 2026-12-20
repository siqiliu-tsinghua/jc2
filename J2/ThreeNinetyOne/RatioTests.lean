module

public import J2.ThreeNinetyOne.RatioAngle
public import J2.ThreeNinetyOne.RatioPoint
public import J2.MomentOrder.Shallow

/-! # Reading the moment of degree six on the slope 11/13 -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Ratio
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V R : Plane K} {A B S f g : K[X]} {z a J v : K} {i j : ℕ}

namespace Point
variable (h : Point P Q R f z J)
include h

theorem early (hj : j ≤ 4) (hi : i ≤ 11) (hg : i < 9 ∨ X ∣ g) (hwgt : 13*i < 88+11*j)
    (hw : AtIndex (P^6) (vertical ((X-C z)^j*g)*Q) 108 240 i v) : v = 0 := by
  obtain ⟨U,V,path,_,t⟩ := (h.chart h.heavy (by decide)).forced
    (a := 11) (b := 13) (by decide +kernel) (by decide) rfl
  obtain ⟨α,T,hu⟩ := path.carry_powers
  have hm : Carry (center z (P^6)) (center z Q) (U^6) V α T := by
    rw [map_pow,← pow_one (center z Q),← pow_one V]
    exact hu 6 1
  obtain ⟨W,hW,_⟩ := MomentOrder.vertical_factor t.ap (by decide : 11 < 13)
    α (zoom 11 13 T) (g := g) (z := z) (d := j) rfl
  exact hm.early (h.read hi (hg.imp_right (fun hh => dvd_mul_of_dvd_right hh _)) hw) (by decide) t.ap t.bp (t.first.inward_power 6)
    t.second (d := 11*j) ⟨W,hW⟩ (by omega) (by omega)

theorem late (hw : AtIndex (P^6) (vertical ((X-C z)^5*X)*Q) 108 240 11 0) : False := by
  obtain ⟨U,V,path,h',t⟩ := (h.chart h.heavy (by decide)).forced
    (a := 11) (b := 13) (by decide +kernel) (by decide) rfl
  obtain ⟨G,hG,hn⟩ := order_factor h.monic.ne_zero z
  rw [h.heavy] at hG
  have hh := t.endForm h' path h.first h.second (h.centered z) hG (d := 1) rfl (by decide)
    (by decide)
  obtain ⟨f',g',ht⟩ := hh.compress (by norm_num [h.jn]) (by decide) (by decide) (by decide) (q := 8) rfl
  obtain ⟨α,T,hu⟩ := path.carry_powers
  have hm : Carry (center z (P^6)) (center z Q) (U^6) V α T := by
    rw [map_pow,← pow_one (center z Q),← pow_one V]
    exact hu 6 1
  obtain ⟨W,hW,hb⟩ := MomentOrder.vertical_factor t.ap (by decide : 11 < 13)
    α (zoom 11 13 T) (g := X) (z := z) (d := 5) rfl
  obtain ⟨S,hS,hs,hd⟩ := hm.leading (h.read (by decide) (Or.inr (dvd_mul_left _ _)) hw) (by decide) t.ap t.bp
    (t.first.inward_power 6) t.second hW rfl (by decide)
    (by rw [t.first.initial_power,natDegree_pow,hh.da])
  rw [zero_mul] at hs
  rw [hb,eval_X,t.first.initial_power] at hd
  exact no_gap ht (by norm_num [h.jn]) h.nz hS hs hd

end Point

end J2.ThreeNinetyOne.Ratio
