module

public import J2.FourHundred.Table
public import J2.RatioMoment.Single
import J2.GD.JetNonzero
import J2.FourHundred.SevenJet

/-! # The second coefficient of the fifth root at a sevenfold place -/

@[expose] public section
noncomputable section
namespace J2.FourHundred
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W G : Plane K} {z w a b J v : K} {f : K[X]} {i j : ℕ}

namespace SevenJet
open Check

variable {K : Type*} [Field K] {f : K[X]}

private def point (f : K[X]) : ℕ → K
  | 2 => f.coeff 1
  | 3 => f.coeff 2
  | 5 => f.coeff 3
  | 7 => f.coeff 4
  | 11 => f.coeff 5
  | 13 => f.coeff 6
  | 17 => f.coeff 7
  | _ => 0

private theorem value_label (hf : f.coeff 0 = 1) (hd : f.natDegree = 7) (j : ℕ) :
    value (point f) (label j) = f.coeff j := by
  match j with
  | 0 => rw [label,value_one,hf]
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rw [label,value_prime _ (by decide)]; rfl
  | j+8 =>
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    rfl

private theorem test : GD.JetNonzero 59 8 5 7 11 1 2 :=
  GD.JetNonzero.of_test (by decide) (by decide) (by decide) (by decide)
    (fun F hf hd => ⟨point F,value_label hf hd⟩) rfl rfl eight_test unit_test exclude

end SevenJet

theorem track13 (g : Routed P Q H z 5 8 40 10 40 10 5 1 10 4 7 ⟨40,5,[]⟩) : False := by
  obtain ⟨U,V,f,J,x,h⟩ := RatioMoment.input g.toBranch g.centered
    (by decide) (by decide) rfl (n := 3) (p := 2) (e := 15) rfl
    (by decide) (by decide) (l := 2) (by decide) (by decide) (by decide +kernel)
  obtain ⟨A,B,T,y,t,hd,h₀,hdiv⟩ := h.read_single (i := 14) (N := 315)
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide : Nat.Coprime 7 5) rfl (d := 1) rfl (by decide)
    (w := 2) rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
  obtain ⟨F,G,hh⟩ := t.compress (by norm_num [h.jn]) (by decide) (by decide)
    (by decide) (q := 18) rfl
  obtain ⟨L,hl,hl'⟩ := GD.jet_truncate 1 hh.rp (by decide : 0 < 2+1) hh.jet.base
  have hn := hh.jet_nonzero (m := 7) (n := 11) (by decide) (by decide) rfl (by decide)
    (by decide) (by decide : Nat.Prime 59) (by decide) (by decide) (by decide) hl hl' SevenJet.test
  exact hn (hh.missing (p := 2) (j := 3) (d := 2) (w := 2) (by decide) (by decide)
    (by decide) rfl rfl hd h₀ hdiv hl)

end J2.FourHundred
