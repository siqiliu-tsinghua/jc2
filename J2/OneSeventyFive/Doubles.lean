module

public import J2.Poles.DoubleCancel
public import J2.Poles.Three
public import J2.GD.Jet.Pair
public import J2.Poles.Unit
public import J2.OneFifty.Endgame

/-! # The full (20,5) family with s = 2r − 1 and a double root -/

@[expose] public section
noncomputable section
namespace J2.OneSeventyFive
open Polynomial Residue Poles
variable {K : Type*} [Field K] [CharZero K] {P Q R H : Plane K}
  {f S : Polynomial K} {t w z J : K} {r s : ℕ}

theorem pair (h : Cancel f [t,w] 2 3) (ht : t ≠ 0) (hw : w ≠ 0) (htw : t ≠ w)
    (hf : f.Monic) (hd : f.natDegree = 5) (hs : Clock 4 5 f S 1)
    (he : f = X^1*(X-C t)^2*(X-C w)^2) : False := by
  obtain ⟨c,p,hc,hp,hh⟩ := h
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at hp
  have h₁ := hh t (by simp)
  have h₂ := hh w (by simp)
  rw [amplitude_factor (show f = (X-C t)^2*(X*(X-C w)^2) by rw [he]; ring)] at h₁
  rw [amplitude_factor (show f = (X-C w)^2*(X*(X-C t)^2) by rw [he]; ring)] at h₂
  simp only [eval_mul,eval_X,eval_pow,eval_sub,eval_C] at h₁ h₂
  have hpn := left_ne_zero_of_mul (h₁.trans_ne hc)
  rw [show p w = -p t by linear_combination hp] at h₂
  have h₃ : t^2+w^2 = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero hpn (pow_ne_zero 4 (sub_ne_zero.mpr htw)))
    linear_combination h₁-h₂
  obtain ⟨b,hb⟩ := GD.pair hs hf (by rw [hd]) (by decide) (by decide) (by decide)
    he ht hw htw.symm
  have ha := hb 1 (by decide) (by decide)
  have hd' := hb 2 (by decide) (by decide)
  push_cast at ha hd'
  have h₄ : b^2 = 0 := by linear_combination 3/5*h₃ - 1/5*hd'
  have hb' := (sq_eq_zero_iff.mp h₄)
  rw [hb'] at ha
  have h₅ : w = -t := by linear_combination 1/3*ha
  rw [h₅] at h₃
  exact pow_ne_zero 2 ht (by linear_combination h₃/2)

theorem step (h : r.Coprime s) (hr : 0 < r) (u : ℕ)
    (h₁ : (↑(r*5:ℕ):ℤ) ∣ (↑(s*5:ℕ):ℤ)*u)
    (h₂ : (↑(r*5:ℕ):ℤ) ∣ (↑(4:ℕ):ℤ)*u) : r*5 ∣ u := by
  have ha : r*5 ∣ s*5*u := by exact_mod_cast h₁
  have hb : r*5 ∣ 4*u := by exact_mod_cast h₂
  rw [mul_right_comm] at ha
  obtain ⟨v,rfl⟩ := h.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_right (by decide : 0 < 5) ha)
  rw [mul_left_comm] at hb
  exact Nat.mul_dvd_mul_left r ((show Nat.Coprime 5 4 by decide).dvd_of_dvd_mul_left
    (Nat.dvd_of_mul_dvd_mul_left hr hb))

variable [IsAlgClosed K]

omit [IsAlgClosed K] in
theorem obstruction (hf : f.Monic) (hd : f.natDegree = 5) (hs : ∃ S, Clock 4 5 f S 1)
    (h₀ : f.rootMultiplicity 0 = 1) (ht : f.rootMultiplicity t = 2)
    (gather : ∀ (xs : List K), (0::xs).Nodup → (∀ z ∈ xs, f.rootMultiplicity z = 2) →
      (∀ z : K, z ∉ xs → f.rootMultiplicity z ≤ 1) → Cancel f xs 2 3) : False := by
  obtain ⟨S,hS⟩ := hs
  have ht₀ : t ≠ 0 := by rintro rfl; omega
  by_cases h' : ∀ z : K, z ≠ t → f.rootMultiplicity z ≤ 1
  · exact (gather [t] (by simp [ht₀.symm]) (by simp [ht]) (by simpa using h')).singleton (by decide)
  push Not at h'
  obtain ⟨w,hwt,hw⟩ := h'
  have hw₀ : w ≠ 0 := by rintro rfl; omega
  have h₂ := three_orders hf.ne_zero ht₀.symm hw₀.symm hwt.symm
  rw [hd] at h₂
  have hw₂ : f.rootMultiplicity w = 2 := by omega
  have hc := gather [t,w] (by simp [ht₀.symm,hw₀.symm,hwt.symm]) (by simp [ht,hw₂]) (by
    intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hz
    have := three_orders hf.ne_zero hz.1 hz.2 hwt.symm
    rw [hd] at this
    omega)
  exact pair hc ht₀ hw₀ hwt.symm hf hd hS
    (three_exact hf hd ht₀ hw₀ hwt.symm h₀ ht hw₂)

theorem doubles (h : Data r s 5 4 5 1 P Q R f J) (hr : s+1 = r*2)
    (hs : Sieve.children r s 5 4 2 (Sieve.survives r s 2) = false)
    (h₀ : f.rootMultiplicity 0 = 1) (ht : f.rootMultiplicity t = 2) : False := by
  have hr' := h.left
  let i := r*5-3
  have hi : i+3 = r*5 := by unfold i; omega
  have he : s*5 = i*2+1 := by omega
  have hco : i.Coprime s := by
    have hd := Nat.dvd_sub (dvd_mul_of_dvd_left (Nat.gcd_dvd_right i s) 5)
      (dvd_mul_of_dvd_left (Nat.gcd_dvd_left i s) 2)
    rw [he,Nat.add_sub_cancel_left] at hd
    exact Nat.eq_one_of_dvd_one hd
  have hh : s*((r+s)*5-4) = i*((r+s)*2-1) := by
    rw [show (r+s)*5-4 = i*3 by omega,show (r+s)*2-1 = s*3 by omega]
    ring
  have hl : (↑(r*5:ℕ):ℤ) > (↑(r*5:ℕ)+i-↑(s*5:ℕ))*r := by
    rw [show (↑(r*5:ℕ):ℤ)+i-↑(s*5:ℕ) = 2 by omega]
    omega
  have hz : entry R i (r*5-1) = 0 := by
    by_contra hn
    have := h.table.numerator _ (MvPolynomial.mem_support_iff.mpr hn)
    rw [wt_dir,idx_left,idx_right] at this; omega
  have gather (xs : List K) (hxs : (0::xs).Nodup) (h₁ : ∀ z ∈ xs, f.rootMultiplicity z = 2)
      (h₂ : ∀ z : K, z ∉ xs → f.rootMultiplicity z ≤ 1) : Cancel f xs 2 3 :=
    h.double_cancel hr (by decide) (by decide) hs hco hh he (by decide) hl
      (by omega) hxs h₁ h₂ hz
  exact obstruction h.monic h.degree h.clock h₀ ht gather

theorem no_split (test : ℕ → ℕ → ℕ → Bool) : Sieve.children r s 5 4 2 test = false := by
  by_contra hh
  have he := Bool.eq_true_of_not_eq_false hh
  simp only [Sieve.children,Sieve.someUpTo,List.any_eq_true,List.mem_range,
    Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨b,hb,hb',a,ha,⟨h₁,h₂,_,h₃,h₄,_⟩,_⟩ := he
  have : a ≤ 4 := by omega
  interval_cases b <;> interval_cases a <;> first
    | exact h₄ (by decide)
    | exact absurd h₃ (by decide)

theorem family (h : Branch P Q H z 25 r s 20 5 5 1 5 4 2) (hr : s+1 = r*2) :
    False := by
  obtain ⟨U,V,W,F,j,g,ht,h₀⟩ := input h (γ := 6) rfl rfl
  have hh := h.col_zero
  have hz : F.rootMultiplicity 0 = 1 := by omega
  obtain ⟨P',Q',R',u⟩ := g.unit (by decide) (by decide) (by omega) (by omega)
    (step g.coprime (by have := g.left; omega))
  exact doubles u hr (no_split _) hz ht

theorem exclude100 (h : Branch P Q H z 25 4 7 20 5 5 1 5 4 2) : False := family h rfl

end J2.OneSeventyFive
