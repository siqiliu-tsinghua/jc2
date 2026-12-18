module

public import J2.ThreeSixty.ThirteenCert
public import J2.GD.JetNonzero
public import J2.RatioMoment.Selected
public import J2.Path.SingleOrbit
public import J2.Cover.Full
public import J2.Path.Apply

/-! # The weighted first moment at a thirteenfold pole -/

@[expose] public section
noncomputable section
namespace J2.ThreeSixty
open Polynomial Residue Poles
open scoped Classical

namespace ThirteenCert
open Check

variable {K : Type*} [Field K] {f : K[X]}

def point (f : K[X]) : ℕ → K
  | 2 => f.coeff 1
  | 3 => f.coeff 2
  | 5 => f.coeff 3
  | 7 => f.coeff 4
  | 11 => f.coeff 5
  | _ => 0

theorem value_label (hf : f.coeff 0 = 1) (hd : f.natDegree = 5) (j : ℕ) :
    value (point f) (label j) = f.coeff j := by
  match j with
  | 0 => rw [label,value_one,hf]
  | 1 | 2 | 3 | 4 | 5 => rw [label,value_prime _ (by decide)]; rfl
  | j+6 =>
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    rfl

theorem test : GD.JetNonzero 29 5 2 5 13 1 3 :=
  GD.JetNonzero.of_test (by decide) (by decide) (by decide) (by decide)
    (fun F hf hd => ⟨point F,value_label hf hd⟩) rfl rfl five_test unit_test exclude

theorem pole [CharZero K] [IsAlgClosed K] {A B W : K[X]} {u J : K}
    (h : EndForm 2 5 13 5 A B u J) (hn : J ≠ 0)
    (hd : W.degree < 52) (hr : W.coeff 51 = 0) (ht : A^2 ∣ X^1*B^1-W) : False := by
  obtain ⟨f,g,hh⟩ := h.compress hn (by decide) (by decide) (by decide) (q := 18) rfl
  obtain ⟨l,hl,hl'⟩ := GD.jet_truncate 1 hh.rp (by decide : 0 < 3+1) hh.jet.base
  have hv := hh.jet_nonzero (m := 5) (n := 13) (by decide) (by decide) rfl (by decide)
    (by decide) (by decide : Nat.Prime 29) (by decide) (by decide) (by decide) hl hl' test
  exact hv (hh.missing (p := 1) (j := 2) (d := 3) (w := 1) (by decide) (by decide)
    (by decide) rfl rfl hd hr ht hl)

end ThirteenCert

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {z : K}

theorem thirteen (g : Routed P Q H z 2 5 52 20 52 20 3 1 8 2 13 ⟨52,4,[]⟩) : False := by
  obtain ⟨hz,hl⟩ := g.toBranch.single_orbit (l := 4) (by decide) (by decide +kernel)
  obtain ⟨_,_,_,_,h,_,_⟩ := Cover.full g.toBranch (γ := 4) rfl rfl
  have t := RatioMoment.of_data h hz hl (by decide) (by decide : 0 < 2) 1
    (by decide) (by decide) (by decide) (by decide)
  obtain ⟨A,B,T,x,s,hd,h₀,hdiv⟩ := t.read (w := 1) (i := 9) (N := 200) (d := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide : Nat.Coprime 3 5) rfl rfl (by decide) rfl (by decide) (by decide)
    (by decide +kernel)
  exact ThirteenCert.pole s (by norm_num [h.jn]) hd h₀ hdiv

end J2.ThreeSixty
