module

public import J2.TwentyOne360.Certificate
public import J2.GD.JetNonzero

/-! # A nonzero first moment at a sevenfold child -/

@[expose] public section
noncomputable section
namespace J2.TwentyOne360
open Polynomial Residue Poles
open scoped Classical

namespace Certificate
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

theorem test : GD.JetNonzero 29 4 3 7 9 1 3 :=
  GD.JetNonzero.of_test (by decide) (by decide) (by decide) (by decide)
    (fun F hf hd => ⟨point F,value_label hf hd⟩) rfl rfl four_test unit_test exclude

theorem pole [CharZero K] [IsAlgClosed K] {A B W : K[X]} {u J : K}
    (h : EndForm 3 4 7 3 A B u J) (hn : J ≠ 0)
    (hd : W.degree < 21) (hr : W.coeff 20 = 0) (ht : A ∣ X^1*B-W) : False := by
  obtain ⟨f,g,hh⟩ := h.compress hn (by decide) (by decide) (by decide) (q := 16) rfl
  obtain ⟨l,hl,hl'⟩ := GD.jet_truncate 1 hh.rp (by decide : 0 < 3+1) hh.jet.base
  have hv := hh.jet_nonzero (m := 7) (n := 9) (by decide) (by decide) rfl (by decide)
    (by decide) (by decide : Nat.Prime 29) (by decide) (by decide) (by decide) hl hl' test
  exact hv (hh.missing (p := 1) (j := 1) (d := 3) (w := 1) (by decide) (by decide)
    (by decide) rfl rfl hd hr (by simpa using ht) hl)

end Certificate

end J2.TwentyOne360
