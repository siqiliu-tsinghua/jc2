module

public import J2.Seven360.Local
public import J2.Seven348.Triple.Read

/-! # Radial derivatives at the two sites -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

namespace Fourth

open TwoTwentyEight DoubleSeven Seven348.Cleared Seven348.Triple
open Residue hiding line

variable {K : Type*} [Field K] {P Q U V Z : Plane K} {s : Finset K}
    {f T N H L F G M A B D R : K[X]} {ε g J a b c d z w u : K} {n i j k : ℕ}


structure EndSite (T : K[X]) (z ε g : K) : Prop where
  simple : (derivative T).eval z = ε
  unit : ε ≠ 0
  expand : taylor z T = X * (C ε+X)
  norm : g*ε = 1

theorem EndSite.jet (p : EndSite T z ε g) :
    Jet (C ε + X) ε (g*ε) (0*ε) := by
  rw [p.norm]
  constructor <;> simp [coeff_X]

theorem EndSite.entries (p : EndSite T z ε g) (he : coeffX Z i = T^k*B) :
    entry (center z Z) i k = ε^k*B.eval z ∧
    entry (center z Z) i (k+1) = ε^k*((derivative B).eval z+k*g*B.eval z) := by
  have hw := ((p.jet.pow k).mul (Jet.tay B z))
  have hh := congrArg (taylor z) he
  rw [taylor_mul,taylor_pow,p.expand,mul_pow,mul_assoc] at hh
  have hr (j : ℕ) :
      entry (center z Z) i (k+j) = ((C ε + X)^k*taylor z B).coeff j := by
    rw [← coeffX_coeff,coeffX_center,← taylor_apply,hh,add_comm k j,coeff_X_pow_mul]
  exact ⟨(hr 0).trans hw.left,(hr 1).trans (hw.middle.trans (by ring))⟩

theorem EndSite.radial (p : EndSite T z ε g)
    (t : Site P Q (MvPolynomial.C (ε^7)⁻¹*center z Z) a J)
    (he : coeffX Z i = T^k*B) (hk : k+1 ≠ 7) (hi : 2*i+k=14) (c : K) :
    let W := MvPolynomial.C (ε^7)⁻¹*center z Z
    let F := TwoTwentyEight.line 14 0 W
    let G := TwoTwentyEight.line 14 1 W
    F.coeff k = (ε^7)⁻¹*ε^k*B.eval z ∧
    (firstRow g c F G).coeff (k+1) =
      2*(ε^7)⁻¹*ε^k*((derivative B).eval z+(k-7)*g*B.eval z) := by
  obtain ⟨h₀,h₁⟩ := p.entries he
  dsimp only
  rw [first_coeff _ _ hk,
    line_entry (d := 14) t.z (i := 0) (j := k) (k := i) (by omega),
    line_entry (d := 14) t.z (i := 1) (j := k+1) (k := i) (by omega),
    entry_scale,entry_scale,h₀,h₁]
  constructor <;> ring

theorem EndSite.layers (hz : z ∈ s) (p : EndSite (nodes s) z ε g) :
    let S := MvPolynomial.C (ε^7)⁻¹*center z (Seven348.Cleared.den s)
    TwoTwentyEight.line 7 0 S = X^7 ∧ TwoTwentyEight.line 7 1 S = 7*C g*X^8 ∧
    TwoTwentyEight.line 7 2 S = (21*C g^2+7*C 0)*X^9 := by
  have ht := (den_weight hz).C_mul (ε^7)⁻¹
  dsimp only
  rw [Seven348.Cleared.den,center_vertical,← taylor_apply,taylor_pow,p.expand,mul_pow,
    ← vertical_C,← map_mul] at ht ⊢
  have hy := p.jet.pow 7
  norm_num [Nat.choose] at hy
  have he := p.unit
  rw [line_monomial (d := 7) ht,line_monomial (d := 7) ht,line_monomial (d := 7) ht,
    coeff_C_mul,coeff_C_mul,coeff_C_mul,show 0+7 = 7+0 from rfl,add_comm 1,add_comm 2,
    coeff_X_pow_mul,coeff_X_pow_mul,coeff_X_pow_mul,hy.left,hy.middle,hy.right,
    inv_mul_cancel₀ (pow_ne_zero _ he),map_one,one_mul]
  rw [mul_left_comm (ε^7)⁻¹ _ (ε^7),mul_left_comm (ε^7)⁻¹ _ (ε^7),
    inv_mul_cancel₀ (pow_ne_zero _ he)]
  norm_num [map_add,map_mul,map_pow,map_ofNat]

end Fourth

end J2.Seven360
