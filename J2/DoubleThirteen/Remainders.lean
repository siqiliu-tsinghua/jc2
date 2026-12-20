module

public import J2.DoubleThirteen.Principal
public import J2.DoubleThirteen.Approximation

/-! # The four residue conditions contradict the quadratic source -/

@[expose] public section
noncomputable section
namespace J2.DoubleThirteen
open Polynomial Residue
open scoped Classical

variable {K : Type*} [Field K]
  {P Q U V H G R S T B : Plane K} {f g L F D A W C₀ : K[X]} {a b z J v w u κ t : K}
  {i j l k m n p q d N : ℕ}

open Minors

theorem drop (hf : f.natDegree = 14)
    (hh : ∀ i ≤ 3, ∃ R : K[X], R.natDegree ≤ 12 ∧ f ∣ X^i*g-R) :
    ∃ F, (g-f*F).natDegree ≤ 9 := by
  choose! R hr hd using hh
  have he (j : ℕ) (hj : j < 3) : X*R j = R (j+1) := by
    have hw := dvd_sub (hd (j+1) hj) (dvd_mul_of_dvd_right (hd j hj.le) X)
    rw [pow_succ',mul_assoc, mul_sub X, sub_sub_sub_cancel_left] at hw
    by_contra hn
    have ht := natDegree_le_of_dvd hw (sub_ne_zero.mpr hn)
    have hl := natDegree_mul_le (p := (X : K[X])) (q := R j)
    rw [natDegree_X] at hl
    have := hr j hj.le
    have := hr (j+1) hj
    have := natDegree_sub_le (X*R j) (R (j+1))
    omega
  obtain ⟨F,hF⟩ := hd 0 (by decide)
  rw [pow_zero,one_mul] at hF
  refine ⟨F,?_⟩
  rw [← hF,sub_sub_cancel]
  by_cases hn : R 0 = 0
  · simp [hn]
  have ht := hr 3 (by decide)
  rw [← he 2 (by decide),← he 1 (by decide),← he 0 (by decide),
    ← mul_assoc,← mul_assoc] at ht
  have he' : (X:K[X])*X*X = X^3 := by ring
  rw [he',natDegree_mul (pow_ne_zero _ X_ne_zero) hn,natDegree_X_pow] at ht
  omega

variable {T₀ : ℕ → Plane K}

theorem read (h : Residue.Table P (y K^j*Q) R 14 (j+21) 5) :
    (border R).natDegree ≤ 13 ∧ border P ∣ X^j*border Q-border R := by
  constructor
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [border_coeff]
    by_contra hn
    have ht := h.low _ (MvPolynomial.mem_support_iff.mpr hn)
    rw [wt_axis,idx_right] at ht
    omega
  obtain ⟨L,_,he⟩ := h.div
  apply_fun border at he
  rw [map_add,map_mul,map_mul,map_pow,border_y] at he
  exact ⟨_,eq_sub_iff_add_eq.mpr he.symm |>.symm⟩

theorem exclude [CharZero K] [IsAlgClosed K]
    (ht : ∀ j, Residue.Table P (y K^j*Q) (T₀ j) 14 (j+21) 5)
    (hf : (border P).natDegree = 14) (hg : (border Q).natDegree = 21)
    (hs : (GD.theta 3 2 (border P) (border Q)).natDegree = 3)
    (hh : ∀ n, 2 ≤ n → n ≤ 4 → (principalDet (forward T₀ 14) n).coeff 0 = 0) : False := by
  obtain ⟨a,b,hab,hm⟩ := four hh
  let L := C a*X-C b
  have hl : L.natDegree ≤ 1 := (natDegree_sub_le ..).trans (by simp [
    (natDegree_C_mul_le a X).trans (le_of_eq natDegree_X)])
  have hn : L ≠ 0 := by
    intro h
    have ha := congrArg (fun p : K[X] => p.coeff 1) h
    have hb := congrArg (fun p : K[X] => p.coeff 0) h
    simp [L] at ha hb
    exact hab.elim (· ha) (· hb)
  suffices ∃ F, (L*border Q-border P*F).natDegree ≤ 9 by
    obtain ⟨F,hF⟩ := this
    exact no_approximation hf hg hs hl hn hF
  apply drop hf
  intro i hi
  obtain ⟨hd,hdv⟩ := read (ht i)
  obtain ⟨he,hev⟩ := read (ht (i+1))
  refine ⟨C a*border (T₀ (i+1))-C b*border (T₀ i),?_,?_⟩
  · have hw := hm i hi
    simp only [forward,slice_coeff,Nat.reduceSub] at hw
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [coeff_sub,coeff_C_mul,coeff_C_mul]
    rcases (by omega : j = 13 ∨ 13 < j) with rfl|hj
    · rw [border_coeff,border_coeff]
      exact hw
    rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt hj),
      coeff_eq_zero_of_natDegree_lt (he.trans_lt hj)]
    ring
  convert dvd_sub (dvd_mul_of_dvd_right hev (C a)) (dvd_mul_of_dvd_right hdv (C b)) using 1
  dsimp [L]
  ring

end J2.DoubleThirteen
