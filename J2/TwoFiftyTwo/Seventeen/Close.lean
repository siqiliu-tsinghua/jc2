module

public import J2.TwoFiftyTwo.Seventeen.Outer
public import J2.Seventeen.Physical

/-! # The seventeenfold root with two light levels or a single level of mass six -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K}
    {z J : K} {f : K[X]} {M : ℕ → ℕ → K}

namespace Seventeens
variable {m : ℕ} (h : Seventeens P Q f J m)
include h

theorem small (j : ℕ) (hj : j ≤ 2) :
    ∃ B R, Piece P (y K^j*Q) B R (2*m) 100 ∧ border B = border P ∧ entry R 7 (2*m-1) = 0 := by
  have := h.size
  exact h.hp.cutoff h.hq h.origin (by decide) (d := 6) rfl (by omega) (by omega)
    h.equation (k := 1) (by decide) (by decide) (by decide)

theorem vanish (t : Seventeen.Values P Q M) (j : ℕ) (hj : j ≤ 2) : M 7 j = 0 := by
  obtain ⟨B,R,hr,hb,he⟩ := h.small j hj
  exact ((t 7 (by decide) j).unique (h.value hr hb (by decide : 7 ≤ 8)) (by decide)).trans he

theorem fourth_zero (hl : GD.lightTestBefore (2*m) 1 12 (12*2) = false)
    (t : Seventeen.Values P Q M) {g s u : K[X]}
    (a : Seventeen.Site P Q g s u (f.coeff 17) J) : M 8 4 = 0 := by
  have := h.size
  obtain ⟨z,W,hW,hd⟩ := h.fourth hl
  obtain ⟨B,R,hr,hb,_⟩ := h.small 0 (by decide)
  rw [pow_zero,one_mul] at hr
  obtain ⟨T,hT⟩ := hr.multiply (by omega) (y K^4)
  have hv (i : ℕ) (hi : i ≤ 8) : M i 4 = entry T i (2*m-1) :=
    (t i hi 4).unique (h.value hT hb hi) (by omega)
  have he := hW.linear_eval h.origin (by omega) hT hb (by decide : 7+1 < 100)
  have hw : Bound (inward 1 3) (y K^4*Q) (-55) := by
    simpa using (Seventeen.weight_y K 4).mul a.q
  have hh := (t 7 (by decide) 4).early (by decide) (by decide : 0 < 1) (by decide : 0 < 3)
    a.p (n := 55) hw (by decide) (by decide)
  rw [← hv 7 (by decide),← hv 8 (by decide),hh,mul_zero,sub_zero,
    coeff_eq_zero_of_natDegree_lt (by omega)] at he
  exact he

theorem flat (hl : GD.lightTestBefore (2*m) 1 12 (12*2) = false) :
    ∃ (M : ℕ → ℕ → K) (g s u : K[X]), Seventeen.Values P Q M ∧
      Seventeen.Site P Q g s u (f.coeff 17) J ∧ M 7 2 = 0 ∧ M 7 1 = 0 ∧ M 8 4 = 0 := by
  obtain ⟨B,R,hr,hb,_⟩ := h.small 0 (by decide)
  rw [pow_zero,one_mul] at hr
  obtain ⟨M,t⟩ := h.values hr hb
  obtain ⟨g,s,u,a⟩ := h.site
  exact ⟨M,g,s,u,t,a,h.vanish t 2 (by decide),h.vanish t 1 (by decide),h.fourth_zero hl t a⟩

omit h in
theorem impossible (w : Seventeens P Q f J) : False := by
  obtain ⟨M,g,s,u,t,a,h₂,h₁,h₄⟩ := w.flat (by decide +kernel)
  exact w.exclude_zero a t h₂ h₁ h₄

end Seventeens

theorem seventeen (g : Routed P Q H z 2 3 63 21 57 21 3 1 6 2 17 ⟨57,3,[]⟩) : False := by
  obtain ⟨U,V,F,L,h⟩ := seventeen_input g
  exact h.impossible

end J2.TwoFiftyTwo
