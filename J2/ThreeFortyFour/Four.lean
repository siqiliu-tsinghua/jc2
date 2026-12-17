module

public import J2.ThreeFortyFour.Sixth
public import J2.GD.JetNonzero
public import J2.Poles.SingleMoment
public import J2.RatioMoment.Selected
public import J2.Path.SingleOrbit
public import J2.Cover.Full

/-! # The shifted quadruple pole of degrees 294 and 343 -/

@[expose] public section
noncomputable section
namespace J2.ThreeFortyFour
open Polynomial Residue Poles

namespace Sixth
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
  | 19 => f.coeff 8
  | _ => 0

theorem value_label (hf : f.coeff 0 = 1) (hd : f.natDegree = 8) (j : ℕ) :
    value (point f) (label j) = f.coeff j := by
  match j with
  | 0 => rw [label,value_one,hf]
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => rw [label,value_prime _ (by decide)]; rfl
  | j+9 =>
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    rfl

theorem test : GD.JetNonzero 59 7 6 8 9 1 2 :=
  GD.JetNonzero.of_test (by decide) (by decide) (by decide) (by decide)
    (fun F hf hd => ⟨point F,value_label hf hd⟩) rfl rfl seven_test unit_test exclude

theorem pole [CharZero K] [IsAlgClosed K] {A B W : K[X]} {u J : K}
    (h : EndForm 6 7 4 3 A B u J) (hn : J ≠ 0)
    (hd : W.degree < 24) (hr : W.coeff 23 = 0) (ht : A ∣ X*B-W) : False := by
  obtain ⟨f,g,hh⟩ := h.compress hn (by decide) (by decide) (by decide) (q := 17) rfl
  obtain ⟨l,hl,hl'⟩ := GD.jet_truncate 1 hh.rp (by decide : 0 < 2+1) hh.jet.base
  have hv := hh.jet_nonzero (m := 8) (n := 9) (by decide) (by decide) rfl (by decide)
    (by decide) (by decide : Nat.Prime 59) (by decide) (by decide) (by decide) hl hl' test
  exact hv (hh.missing (p := 1) (j := 1) (d := 2) (w := 1) (by decide) (by decide)
    (by decide) rfl rfl hd hr (by simpa using ht) hl)

end Sixth

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {z : K}

theorem four (g : Routed P Q H z 6 7 42 7 42 7 7 1 7 6 4 ⟨42,7,[]⟩) : False := by
  obtain ⟨hz,hl⟩ := g.toBranch.single_orbit (l := 1) (by decide) (by decide +kernel)
  obtain ⟨_,_,_,_,h,_,_⟩ := Cover.full g.toBranch (γ := 8) rfl rfl
  have t := RatioMoment.of_data h hz hl (by decide) (by decide : 0 < 1) 1
    (by decide) (by decide) (by decide) (by decide)
  have hq := t.quiet_light (i := 10) (N := 128) (by decide) (by decide) hl
    (by decide) (by decide +kernel) (by decide : Nat.Coprime 5 3) rfl
    (by decide) (by decide) (by decide) (by decide +kernel)
  obtain ⟨A,B,T,x,s,hd,h₀,hdiv⟩ := t.read_of_quiet (i := 10) (N := 128)
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide : Nat.Coprime 5 3) rfl (d := 1) rfl (by decide)
    (w := 1) rfl (by decide) (by decide) hq
  exact Sixth.pole s (by norm_num [h.jn]) hd h₀ (by simpa using hdiv)

end J2.ThreeFortyFour
