module

public import J2.Cover.Orbit
public import J2.Cover.Full
public import J2.Poles.Unit
public import J2.Poles.DoubleCancel

/-! # Trace cancellation on a double cover with a single orbit of double roots -/

@[expose] public section
noncomputable section
namespace J2
open Polynomial

variable {K : Type*} [Field K] {f L : Polynomial K} {e : ℕ}

theorem Orbits.amplitude_pair (h : Orbits f L 2 e) (t : K) :
    amplitude f 2 (-t)^2 = amplitude f 2 t^2 := by
  have hf : f.comp (-X) = C ((-1:K)^e)*f := by
    rw [h.split,mul_comp,pow_comp,X_comp,expand_eq_comp_X_pow,comp_assoc,pow_comp,X_comp,
      neg_sq,neg_eq_neg_one_mul,mul_pow,map_pow,map_neg,map_one,mul_assoc]
  have hp : (f.comp (X+C (-t))).comp (C (-1)*X) = C ((-1:K)^e)*f.comp (X+C t) := by
    rw [← C_comp (p := X+C t) (a := (-1:K)^e),← mul_comp,← hf,comp_assoc,comp_assoc,
      neg_comp,X_comp,add_comp,X_comp,C_comp,map_neg,map_neg,map_one]
    ring_nf
  have he := congrArg (fun p : Polynomial K => p.coeff 2) hp
  rw [comp_C_mul_X_coeff,coeff_C_mul,neg_sq,one_pow,mul_one] at he
  rw [amplitude,amplitude,he,mul_pow,← pow_mul,mul_comm e,pow_mul,neg_sq,one_pow,one_pow,one_mul]

theorem Cancel.double_cover [CharZero K] {t : K} (h : Cancel f [t,-t] 2 3)
    (ho : Orbits f L 2 e) : False := by
  obtain ⟨c,p,hc,hp,ha⟩ := h
  have h₁ := ha t (by simp)
  have h₂ := ha (-t) (by simp)
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at hp
  rw [ho.amplitude_pair,show p (-t) = -p t by linear_combination hp] at h₂
  exact hc (by linear_combination -1/2*h₁ - 1/2*h₂)

namespace OneNinetySix

variable [CharZero K] [IsAlgClosed K] {P Q H : Plane K} {z : K} {r s : ℕ}

theorem step (h : Nat.Coprime r s) (hr : 0 < r) (i : ℕ)
    (ha : (↑(r*7:ℕ):ℤ) ∣ (↑(s*7:ℕ):ℤ)*i)
    (hb : (↑(r*7:ℕ):ℤ) ∣ (5:ℤ)*i) : r*7 ∣ i := by
  have ha' : r*7 ∣ s*7*i := by exact_mod_cast ha
  have hb' : r*7 ∣ 5*i := by exact_mod_cast hb
  rw [mul_right_comm] at ha'
  obtain ⟨j,rfl⟩ := h.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_right (by decide : 0 < 7) ha')
  rw [mul_left_comm] at hb'
  exact Nat.mul_dvd_mul_left r ((show Nat.Coprime 7 5 by decide).dvd_of_dvd_mul_left
    (Nat.dvd_of_mul_dvd_mul_left hr hb'))

theorem no_split (test : ℕ → ℕ → ℕ → Bool) : Sieve.children r s 7 5 2 test = false := by
  by_contra hh
  have he := Bool.eq_true_of_not_eq_false hh
  simp only [Sieve.children,Sieve.someUpTo,List.any_eq_true,List.mem_range,
    Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨b,hb,hb',a,ha,⟨h₁,h₂,_,h₃,h₄,_⟩,_⟩ := he
  have : a ≤ 6 := by omega
  interval_cases b <;> interval_cases a <;> first
    | exact h₄ (by decide)
    | exact absurd h₃ (by decide)

theorem double_family (h : Branch P Q H z 28 r s 21 7 7 2 7 5 2) (hr : s+1 = r*2) :
    False := by
  obtain ⟨L,_,ho,_⟩ := h.positions
  obtain ⟨t,ht,ht',hm⟩ := Cover.orbit h
  obtain ⟨U,V,R,J,g,_,_⟩ := Cover.full h rfl rfl
  obtain ⟨h₀,h₀'⟩ := Cover.positive_zero h
  have hs := g.left
  obtain ⟨U',V',R',g'⟩ := g.unit (by decide) (by decide) h₀ (by omega)
    (step g.coprime (by omega))
  let i := r*7-4
  have hi : i+4 = r*7 := by unfold i; omega
  have he : s*7 = i*2+1 := by omega
  have hco : i.Coprime s := by
    have hd := Nat.dvd_sub (dvd_mul_of_dvd_left (Nat.gcd_dvd_right i s) 7)
      (dvd_mul_of_dvd_left (Nat.gcd_dvd_left i s) 2)
    rw [he,Nat.add_sub_cancel_left] at hd
    exact Nat.eq_one_of_dvd_one hd
  have hh : s*((r+s)*7-5) = i*((r+s)*2-1) := by
    rw [show (r+s)*7-5 = i*3 by omega,show (r+s)*2-1 = s*3 by omega]
    ring
  have hl : (↑(r*7:ℕ):ℤ) > (↑(r*7:ℕ)+i-↑(s*7:ℕ))*r := by
    rw [show (↑(r*7:ℕ):ℤ)+i-↑(s*7:ℕ) = 3 by omega]
    omega
  have hz : entry R' i (r*7-1) = 0 := by
    by_contra hn
    have := g'.table.numerator _ (MvPolynomial.mem_support_iff.mpr hn)
    rw [wt_dir,idx_left,idx_right] at this; omega
  have hn : t ≠ -t := by
    intro e
    exact ht (by linear_combination e/2)
  apply Cancel.double_cover (t := t) _ (h.column_positions ho)
  apply g'.double_cancel hr (by decide) (by decide) (no_split _) hco hh he (by decide) hl
    h₀ _ _ _ hz
  · simp [ht,ht.symm,hn]
  · intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact ht' _ rfl
    rw [List.mem_singleton.mp hx]
    exact ht' _ (neg_sq _)
  · intro x hx
    by_cases he' : x = 0
    · subst x; omega
    have hc : x^2 ≠ t^2 := by
      intro he'
      exact hx (by simpa using sq_eq_sq_iff_eq_or_eq_neg.mp he')
    have := hm _ he' hc
    omega

end OneNinetySix

end J2
