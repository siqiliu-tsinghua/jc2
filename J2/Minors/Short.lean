module

public import J2.Minors.Cost

/-! # A large pole is needed for a minor of order one or two -/

@[expose] public section
noncomputable section
namespace J2.Minors
open Polynomial Matrix Residue Hankel Moment

variable {K : Type*} [Field K] {P Q B D : Plane K}
  {h i j m N d k l E F a b n : ℕ} {c : ℤ} {z : K}
  {I J U V : Fin h → ℕ} {M L : ℕ → K[X]}

variable [CharZero K] [IsAlgClosed K]

/-- For a leading minor of order one or two, a unique possible large site
must have at least the full radial mass. -/
theorem Table.large_site (t : Table P Q B (k+l) N d M)
    (hk : 0 < k) (hl : 0 < l) (hh : 0 < h) (hh' : h ≤ 2)
    (hs : Ratio P Q E F c) (hc : c*↑(k+l:ℕ) ≤ E) (hi : i+(h+2*d+2)*E < N)
    (hI : ∀ r, I r ≤ d) (hJ : ∀ s, J s ≤ d) (ha : (block M I J).det.coeff i ≠ 0)
    (ht : h*E+i ≤ h*F+h*h) (hz : (border B).rootMultiplicity z = k)
    (hw : ∀ x, x ≠ z → 2*(border P).rootMultiplicity x < E) : E ≤ k := by
  by_contra! he
  obtain ⟨p,q,j,r,v,w,x,y,D,G,A,H,hp,hj,td,tg,_,hg,ha',hb'⟩ :=
    t.select hk hl hz (by omega) hI hJ ha
  have hi' : j+(p+2*d+1)*E < N := by
    have := Nat.mul_le_mul_right E (show p+2*d+1 ≤ h+2*d+2 by omega)
    omega
  have ho := td.order hk hs (less_count hc (by omega)) hi'
    (fun a => hI (v a)) (fun a => hJ (w a)) ha'
  have h₂ := tg.cost_with_rounding hl hs (less_count hc (by omega))
    (by have := Nat.mul_le_mul_right E (show 2 ≤ h+2*d+2 by omega); omega : r+2*E < N)
    (fun a => hI (x a)) (fun a => hJ (y a)) hb' (n := 3) (by
      intro t hpos
      have := hw t (by rintro rfl; rw [rootMultiplicity_eq_zero hg] at hpos; omega)
      omega)
  have h₃ : q*F+q*3 ≤ q*E+r := by
    have := Nat.mul_le_mul_left q (show F+3 ≤ E+(F+3-E) by omega)
    rw [mul_add,mul_add] at this
    omega
  have h₄ : p ≠ 0 → p*p+p*F < p*E+j := by
    intro hn
    unfold Order at ho
    have hp' : 0 < (p:ℤ)*p := mul_pos (by omega) (by omega)
    have hu := lt_of_lt_of_le (mul_lt_mul_of_pos_left (show (k:ℤ) < E by omega) hp') ho
    have hv := lt_of_mul_lt_mul_right hu (Int.natCast_nonneg k)
    exact_mod_cast (show (p:ℤ)*p+p*F < p*E+j by omega)
  rw [← hp,add_mul,add_mul p q F] at ht
  have : p ≤ 2 := by omega
  have : q ≤ 2 := by omega
  interval_cases p <;> interval_cases q <;> norm_num at ht h₃ h₄ <;> omega

/-- With three rows, if a preferred site carries less than four fifths
of the radial mass, some other site must carry at least one third.
The two-row contribution on the preferred site costs strictly more than five. -/
theorem Table.third_site {I J : Fin 3 → ℕ} (t : Table P Q B (k+l) N d M)
    (hk : 0 < k) (hl : 0 < l) (hb : 5*k < 4*E)
    (hs : Ratio P Q E F c) (hc : c*↑(k+l:ℕ) ≤ E) (hi : i+(3+2*d+2)*E < N)
    (hI : ∀ r, I r ≤ d) (hJ : ∀ s, J s ≤ d) (ha : (block M I J).det.coeff i ≠ 0)
    (ht : 3*E+i ≤ 3*F+9) (hz : (border B).rootMultiplicity z = k) :
    ∃ x ≠ z, E ≤ 3*(border P).rootMultiplicity x := by
  by_contra! hw
  obtain ⟨p,q,j,r,v,w,x,y,D,G,A,H,hp,hj,td,tg,_,hg,ha',hb'⟩ :=
    t.select hk hl hz (by omega) hI hJ ha
  have hi' : j+(p+2*d+1)*E < N := by
    have := Nat.mul_le_mul_right E (show p+2*d+1 ≤ 3+2*d+2 by omega)
    omega
  have ho := td.order hk hs (less_count hc (by omega)) hi'
    (fun a => hI (v a)) (fun a => hJ (w a)) ha'
  have h₂ := tg.cost_with_rounding hl hs (less_count hc (by omega))
    (by have := Nat.mul_le_mul_right E (show 2 ≤ 3+2*d+2 by omega); omega : r+2*E < N)
    (fun a => hI (x a)) (fun a => hJ (y a)) hb' (n := 4) (by
      intro t hpos
      have := hw t (by rintro rfl; rw [rootMultiplicity_eq_zero hg] at hpos; omega)
      omega)
  have h₃ : q*F+q*4 ≤ q*E+r := by
    have := Nat.mul_le_mul_left q (show F+4 ≤ E+(F+4-E) by omega)
    rw [mul_add,mul_add] at this
    omega
  have h₄ : p ≠ 0 → 5*(p*p)+4*(p*F) < 4*(p*E+j) := by
    intro hn
    have hu := mul_lt_mul_of_pos_left (show 5*(k:ℤ) < 4*E by omega)
      (show 0 < (p:ℤ)*p from mul_pos (by omega) (by omega))
    have hv : 5*((p:ℤ)*p) < 4*(p*E+j-p*F) := by
      apply lt_of_mul_lt_mul_right _ (Int.natCast_nonneg k)
      unfold Order at ho
      linear_combination hu + 4*ho
    exact_mod_cast (show 5*((p:ℤ)*p)+4*(p*F) < 4*(p*E+j) by omega)
  rw [← hp,add_mul,add_mul p q F] at ht
  have : p ≤ 3 := by omega
  have : q ≤ 3 := by omega
  interval_cases p <;> interval_cases q <;> norm_num at ht h₃ h₄ <;> omega

end J2.Minors
