module

public import J2.Twenty345.ThirdRow.Jet
public import J2.GD.Flux.First

/-! # The polynomial correction corresponding to the logarithmic derivative of the triple factor -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.ThirdRow
open Polynomial GD Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] {f F p W L : K[X]}
  {a b z J s α A : K} {P Q R : Plane K} {i j k n : ℕ}

/-- For f = F³L this polynomial equals 5f²(F′/F)′ − ff′(F′/F).
The factor F⁴ gives the precise order required at each triple root. -/
def pole (F L : K[X]) := F^4*L*
  (5*F*L*derivative (derivative F)-8*L*(derivative F)^2-F*derivative F*derivative L)

omit [CharZero K] in
private theorem account (hs : f = F^3*L) :
    20*F^2*pole F L =
    100*f^2*(F*derivative (derivative F)-(derivative F)^2)-20*f*derivative f*F*derivative F := by
  rw [hs,derivative_mul,derivative_pow,pole]
  norm_num [map_ofNat]
  ring

omit [CharZero K] in
private theorem corrected (hs : f = F^3*L) (hf : f ≠ 0) {t : ℕ} (ht : 0 < t) :
    ∃ W : K[X], 10*f^2*(10*f*derivative W - ((t:K[X])*10+2)*derivative f*W) =
      20*f^(t+1)*pole F L := by
  have hF : F ≠ 0 := by intro he; rw [hs,he,zero_pow (by decide),zero_mul] at hf;contradiction
  have hd : F ∣ f^t*derivative F := by
    apply dvd_mul_of_dvd_left
    apply (show F ∣ f from hs ▸ dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _).trans
    exact dvd_pow_self _ ht.ne'
  obtain ⟨W,hw⟩ := hd
  refine ⟨W,?_⟩
  have hw' := congrArg derivative hw
  rw [derivative_mul,derivative_mul] at hw'
  apply mul_left_cancel₀ (pow_ne_zero 2 hF)
  rw [pow_succ]
  linear_combination
    -100*f^3*F*hw' +
    100*f^2*F*derivative F*scaled_derivative_pow f t +
    (100*f^3*derivative F+10*f^2*((t:K[X])*10+2)*derivative f*F)*hw -
    f*f^t*account hs

/-- Subtracting the explicit pole term from 50 times the third row
reduces the residue condition to the polynomial primitive criterion. -/
theorem clear [IsAlgClosed K] (h : Input P Q R f J) (hp : coeffX P 1 = 0)
    (hs : f = F^3*L) (ho : FirstOrder f (50*coeffX P 3-C A*pole F L) 2) :
    ∃ U, correction 2 5 f U = 9*C J*(50*coeffX P 3-C A*pole F L) := by
  obtain ⟨t,W,ht,hw⟩ := raw h hp
  obtain ⟨V,hv⟩ := corrected hs h.monic.ne_zero (t := t) (by omega)
  let D := 1000*W-9*C J*C A*V
  have hd : derivative D = 1000*derivative W-9*C J*C A*derivative V := by
    simp [D,derivative_mul]
  have he : (↑(10:ℕ):K[X])*f^2*((↑(10:ℕ):K[X])*f*derivative D -
      (↑(t*10+2:ℕ):K[X])*derivative f*D) =
      ((↑(10:ℕ):K[X])-1)*C (20*J)*f^(t+1)*(50*coeffX P 3-C A*pole F L) := by
    rw [hd]
    norm_num [D,map_ofNat]
    linear_combination 1000*hw - 9*C J*C A*hv
  obtain ⟨U,hu⟩ := primitive_clear h.monic.ne_zero (by decide : 0 < 10) (by decide) ho he
  refine ⟨U,?_⟩
  norm_num [correction,map_ofNat] at hu ⊢
  apply mul_left_cancel₀ (by norm_num : (20:K[X]) ≠ 0)
  linear_combination hu

end J2.Twenty345.ThirdRow
