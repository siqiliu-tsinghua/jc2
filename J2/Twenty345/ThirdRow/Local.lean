module

public import J2.Twenty345.ThirdRow.Simple
public import J2.Twenty345.ThirdRow.Pole
public import J2.Poles.Cancel

/-! # Cancellation of the prescribed triple poles and regularity at light roots -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.ThirdRow
open Polynomial GD Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] {f F p W L : K[X]}
  {a b z J s α A : K} {P Q R : Plane K} {i j k n : ℕ}

def prescribed (f p : K[X]) (a : K) : Prop :=
  ∀ z, f.rootMultiplicity z = 3 → X^4 ∣ p.comp (X+C z) ∧
    (p.comp (X+C z)).coeff 4 = 2*a*amplitude f 3 z^2

omit [CharZero K] in
private theorem residue (hs : f = F^3*L) (hz : F.eval z = 0) :
    ∃ q, pole F L = (X-C z)^4*q ∧ q.eval z = -8*amplitude f 3 z^2 := by
  obtain ⟨B,hB⟩ := dvd_iff_isRoot.mpr (show IsRoot F z from hz)
  have hf : f = (X-C z)^3*(B^3*L) := by rw [hs,hB,mul_pow,mul_assoc]
  have hd : (derivative F).eval z = B.eval z := by
    rw [hB,derivative_mul]
    simp
  refine ⟨B^4*L*(5*F*L*derivative (derivative F)-8*L*(derivative F)^2-
    F*derivative F*derivative L),?_,?_⟩
  · rw [pole,hB,mul_pow,mul_assoc,mul_assoc,mul_assoc (B^4)]
  rw [amplitude_factor hf]
  simp only [eval_mul,eval_sub,eval_pow,eval_ofNat,hz,hd]
  ring

theorem triple (hs : f = F^3*L) (hz : F.eval z = 0) (ho : f.rootMultiplicity z = 3)
    (hp : prescribed f p a) (ha : A = -25*a/2) :
    (X-C z)^5 ∣ 50*p-C A*pole F L := by
  obtain ⟨q,hq,hv⟩ := residue hs hz
  obtain ⟨⟨U,hu⟩,hc⟩ := hp z ho
  let V := U.comp (X-C z)
  have hp' : p = (X-C z)^4*V := by
    have he := congrArg (fun g : K[X] => g.comp (X-C z)) hu
    rwa [comp_assoc,add_comp,X_comp,C_comp,sub_add_cancel,comp_X,mul_comp,pow_comp,X_comp] at he
  have hV : V.eval z = 2*a*amplitude f 3 z^2 := by
    rw [hu,show (4:ℕ) = 0 + 4 by decide,coeff_X_pow_mul,coeff_zero_eq_eval_zero] at hc
    simpa [V] using hc
  rw [hp',hq,show 50*((X-C z)^4*V)-C A*((X-C z)^4*q) =
      (X-C z)^4*(50*V-C A*q) by ring,pow_succ]
  apply mul_dvd_mul_left
  rw [dvd_iff_isRoot,IsRoot.def]
  simp only [eval_sub,eval_mul,eval_C,eval_ofNat,hV,hv,ha]
  ring

theorem single (hL : L = (X-C s)^5+C b) (hb : b ≠ 0) (z : K) :
    L.rootMultiplicity z ≤ 1 := by
  by_contra! hi
  have hd := rootMultiplicity_sub_one_le_derivative_rootMultiplicity L z
  have hh : (derivative L).eval z = 0 := by
    by_contra hn
    rw [rootMultiplicity_eq_zero hn] at hd
    omega
  have hz : L.eval z = 0 := by
    by_contra hn
    rw [rootMultiplicity_eq_zero hn] at hi
    omega
  norm_num [hL,derivative_pow,map_ofNat] at hh
  simp [hL,hh,hb] at hz

theorem local_order [IsAlgClosed K] (h : Input P Q R f J) (hp : coeffX P 1 = 0)
    (hs : f = F^3*L) (hL : ∀ z, L.rootMultiplicity z ≤ 1)
    (ho : prescribed f (coeffX P 3) a) (ha : A = -25*a/2) :
    FirstOrder f (50*coeffX P 3-C A*pole F L) 2 := by
  intro z
  by_cases hz : F.eval z = 0
  · have ht := h.upper z
    have h3 : f.rootMultiplicity z = 3 := by
      have hf : F^3*L ≠ 0 := hs ▸ h.monic.ne_zero
      have hF : F ≠ 0 := by intro he; rw [he,zero_pow (by decide),zero_mul] at hf;contradiction
      have hm := (rootMultiplicity_pos hF).mpr (show IsRoot F z from hz)
      rw [hs,rootMultiplicity_mul hf,order_pow hF] at ht ⊢
      omega
    rw [h3,show (2*3:ℕ) = 1+5 by decide,pow_add,pow_one]
    exact mul_dvd_mul_left _ (triple hs hz h3 ho ha)
  have hr : f.rootMultiplicity z ≤ 1 := by
    have hf : F^3*L ≠ 0 := hs ▸ h.monic.ne_zero
    rw [hs,rootMultiplicity_mul hf,rootMultiplicity_eq_zero (by simp [hz] : (F^3).eval z ≠ 0),zero_add]
    exact hL z
  rcases hr.eq_or_lt with he|he
  · have h₀ : f.eval z = 0 := by
      by_contra hn
      rw [rootMultiplicity_eq_zero hn] at he
      contradiction
    have hv : L.eval z = 0 := by simpa [hs,hz] using h₀
    rw [he,show (2*1:ℕ) = 1+1 by decide,pow_add,pow_one]
    apply mul_dvd_mul_left
    rw [dvd_iff_isRoot,IsRoot.def]
    simp [pole,hv,simple h hp he]
  simp [show f.rootMultiplicity z = 0 by omega]

end J2.Twenty345.ThirdRow
