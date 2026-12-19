module

public import J2.Thirteen.Variation
public import J2.Residue.CarryPowers

/-! # Removing a multiple of the denominator before reading the third coefficient -/

@[expose] public section
noncomputable section
namespace J2.Thirteen
open Polynomial GD Residue

variable {K : Type*} [Field K] {P Q H G R B V : Plane K} {m N i : ℕ} {v z J : K}
variable {A D U W S T : K[X]} {p q L : K}

theorem correction (h : localJac 2 5 P Q = x K^0*vertical (C J))
    (hb : (border P).coeff 0 = 0) (hp : coeffX P 1 = 0)
    (hq : coeffX Q 1 = C p*border P^2) (hz : (coeffX Q 3).coeff 0 = 0)
    (ht : AtIndex (P^2) Q m N 3 0) :
    ∃ V, localJac 2 5 P V = x K^0*vertical (C J) ∧ border V = border Q ∧
      coeffX V 1 = 0 ∧ (coeffX V 3).coeff 0 = 0 ∧ AtIndex (P^2) V m N 3 0 := by
  let W := MvPolynomial.C p*(x K^1*P^2)
  have hw : coeffX W 1 = C p*border P^2 := by
    have he : coeffX (x K^1*P^2) 1 = border (P^2) := by simpa only [coeffX_zero] using coeffX_pad (P^2) 1 0
    rw [map_pow] at he
    unfold W
    ext i
    rw [coeffX_coeff,coeff_C_mul,← he,coeffX_coeff,entry,entry,MvPolynomial.coeff_C_mul]
  have he : (coeffX W 3).coeff 0 = 0 := by
    have h₀ : (coeffX (P^2) 2).coeff 0 = 0 := by
      norm_num [sq,coeffX_mul,Finset.sum_range_succ,hp,← coeff_zero_eq_eval_zero,hb]
    rw [← coeffX_pad (P^2) 1 2,coeffX_coeff] at h₀
    unfold W
    rw [coeffX_coeff,entry,MvPolynomial.coeff_C_mul]
    exact mul_eq_zero_of_right _ h₀
  refine ⟨Q-W,?_,?_,by rw [coeffX_sub,hq,hw,sub_self],by rw [coeffX_sub,coeff_sub,hz,he,sub_zero],?_⟩
  · have h₁ := localJac_cancel (E := 2) (F := 5) (T := 5) (s := 2) (r := 1)
      (by decide) (by decide) p P Q
    norm_num [h,W] at h₁ ⊢
    exact h₁
  · simp [W]
  rw [show W = P^2*(MvPolynomial.C p*x K) from by unfold W;ring]
  exact ht.remove _

variable [CharZero K]

theorem stationary_of_detected {k : ℕ} (hpos : 1 ≤ k) (hz : (border P).coeff 0 = 0)
    (hdet : ¬ NoResidue (border P^2) (X*border Q)) (h : EndForm 2 5 k 5 (border P) (border Q) v J) (hn : J ≠ 0)
    (hj : localJac 2 5 P Q = x K^0*vertical (C J))
    (h₀ : (coeffX P 1).coeff 0 = 0) (hd : (coeffX P 1).natDegree < 2*k)
    (hp : X^2 ∣ coeffX P 3) (hd' : (coeffX P 3).natDegree ≤ 2*k+1)
    (hq : (coeffX Q 3).coeff 0 = 0)
    (ht : AtIndex (P^2) Q (2*(2*k)) N 3 0) (hN : 3 < N) : coeffX P 3 = 0 := by
  have ha := h.da
  have hdg : 2 ≤ (border P).natDegree := by omega
  have he : 2*border P*derivative (border Q)-5*derivative (border P)*border Q = C J := by
    simpa using h.eqn
  obtain ⟨hu,c,hc⟩ := first_terms hdg hz h₀ (by omega) hn he (row_one hj)
  obtain ⟨V,hj',hv,hv₁,hv₃,hw⟩ := correction hj hz hu hc hq ht
  have g := row_three hj' hu hv₁
  rw [hv] at g
  obtain ⟨k,c,hk,hc⟩ := third_terms hdg hz hp (by omega) hv₃ he g
  have hm := hw.third hN (by omega) (by rw [map_pow,natDegree_pow,ha])
    (by rw [sq,first_product,hu,zero_mul,mul_zero,add_zero]) hv₁
  rw [hv,map_pow,show coeffX (P^2) 3 = _ from by rw [sq,third_product hu hu]] at hm
  exact obstruction hdg hn he hk hc hm hdet

theorem stationary (h : EndForm 2 5 13 5 (border P) (border Q) v J) (hn : J ≠ 0)
    (hj : localJac 2 5 P Q = x K^0*vertical (C J))
    (h₀ : (coeffX P 1).coeff 0 = 0) (hd : (coeffX P 1).natDegree < 26)
    (hp : X^2 ∣ coeffX P 3) (hd' : (coeffX P 3).natDegree ≤ 27)
    (hq : (coeffX Q 3).coeff 0 = 0)
    (ht : AtIndex (P^2) Q 52 N 3 0) (hN : 3 < N) : coeffX P 3 = 0 := by
  obtain ⟨f,g,hfg⟩ := h.compress hn (by decide) (by decide) (by decide) (q := 18) rfl
  exact stationary_of_detected (k := 13) (by decide) (h.first 0 (by decide) (by decide))
    (detected hfg) h hn hj h₀ hd hp hd' hq ht hN

end J2.Thirteen
