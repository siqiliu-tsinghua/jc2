module

public import J2.TwinTriples.Split
public import J2.Cover.Recover
public import J2.Residue.UnitLeading

/-! # The two triple roots reinforce one another in the centered linear test -/

@[expose] public section
noncomputable section
namespace J2.TwinTriples
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G R : Plane K} {z w v J : K} {f L : K[X]} {i j q : ℕ}

theorem triple (g : Face 2 3 2 3 6 P Q f J) (hz : z ≠ 0) (ho : f.rootMultiplicity z = 3)
    (hv : Value (center z P) (center z (y K*Q)) 6 128 2 0) : False := by
  have h := g.chart ho (by decide)
  have t := Sixfold.three h
  obtain ⟨F,hF,h₀⟩ := order_factor g.monic.ne_zero z
  rw [ho] at hF
  have form := t.endForm h Shifts.refl g.first g.second (g.centered z) hF
    (d := 1) rfl (by decide) rfl
  have hw : Vanishes (center z P) (center z (y K*Q^1)) 6 128 2 := by
    rw [pow_one]; exact hv
  obtain ⟨R,hd,he,hdiv⟩ := hw.unit_leading (by simpa using hz) (by decide)
    t.ap t.bp t.first t.second rfl (by decide) form.da
  rw [pow_one] at hdiv
  have hh := form.triple h₀ (by norm_num [g.jn]) hd (v := 0) (he.trans (zero_mul _).symm) hdiv
  norm_num [g.jn] at hh

theorem Pair.signal (h : Pair P Q H L) (hv : Value P (y K*Q) 12 256 13 0) : False := by
  obtain ⟨α,β,J,hα,_,g⟩ := normalized_child h.base h.tie h.cut h.split
  rw [← pow_one Q,← pow_one (y K)] at hv
  have ht := (hv.weighted_child (by decide) h.tie.ap h.tie.bp h.tie.first h.tie.second
    (j := 2) (M := 128) rfl (by decide)).normalize_child hα β
  have hp := (h.tie.first.focus_character h.tie.bp (u := 1) (by decide) (by decide)).scale α
  have hq := (h.tie.second.focus_character h.tie.bp (u := 1) (by decide) (by decide)).scale β
  rw [pow_one (MvPolynomial.C β*_)] at ht
  obtain ⟨z,hz,ho,hh⟩ := ht.recover_one g.first g.monic g.degree (by decide) (by decide)
    (by decide) hp (hq.weight (by decide) 1) (a := 1) (by decide) (by decide) h.orbit h.mass
  rw [pow_one] at hh
  exact triple g hz ho hh

end J2.TwinTriples
