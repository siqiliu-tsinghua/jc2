module

public import J2.Minors.Cost

/-! # Two possible lower bounds for the cost of a row -/

@[expose] public section
noncomputable section
namespace J2.Minors
open Polynomial Matrix Residue Hankel Moment
open scoped Classical

variable {K : Type*} [Field K] {P Q B : Plane K}
    {h i m N d k l E F n b : ℕ} {c : ℤ} {I J : Fin h → ℕ} {M : ℕ → K[X]}

/-- If a pole of multiplicity k supports r rows, its excess is at
least n times r². For a ≤ 3n this is at least ar minus a−n. -/
private theorem Order.linear (ho : Order k E F h i) (hk : 0 < k) (he : n*k ≤ E)
    (hb : b ≤ 2*n) : h*(n+b)+h*F ≤ h*E+i+b := by
  unfold Order at ho
  have hv : (h:ℤ)*h*n ≤ (h:ℤ)*E+i-h*F := by
    apply le_of_mul_le_mul_right _ (Int.natCast_pos.mpr hk)
    rw [mul_assoc _ (n:ℤ)]
    exact (mul_le_mul_of_nonneg_left (by exact_mod_cast he : (n:ℤ)*k ≤ E)
      (by positivity : (0:ℤ) ≤ h*h)).trans ho
  have ht : h*h*n+h*F ≤ h*E+i := by
    exact_mod_cast (show (h:ℤ)*h*n+h*F ≤ (h:ℤ)*E+i by omega)
  have hl : h*(n+b) ≤ h*h*n+b := by
    rcases h with _|_|r
    · simp
    · simp
    have := Nat.mul_le_mul_left (r+1) hb
    nlinarith [Nat.zero_le (r*r*n)]
  omega

variable [CharZero K] [IsAlgClosed K]

/-- Charge n+b for every row and refund b at most once at each exceptional
site. The remaining roots need only the individual one-row estimate. -/
theorem Table.two_rates {S : Finset K} (t : Table P Q B m N d M)
    (hm : 0 < m) (hs : Ratio P Q E F c) (hc : c*m ≤ E)
    (hi : i+(h+2*d+2)*E < N) (hI : ∀ r, I r ≤ d) (hJ : ∀ s, J s ≤ d)
    (ha : (block M I J).det.coeff i ≠ 0) (hbn : b ≤ 2*n)
    (hb : ∀ z, n*(border B).rootMultiplicity z ≤ E)
    (hw : ∀ z, 0 < (border B).rootMultiplicity z →
      (n+b)*(border P).rootMultiplicity z ≤ E ∨ z ∈ S) :
    h*(n+b)+h*F ≤ h*E+i+S.card*b := by
  induction m using Nat.strong_induction_on generalizing B h i M S with
  | h m ih =>
    by_cases hl : ∀ z, 0 < (border B).rootMultiplicity z →
        (n+b)*(border P).rootMultiplicity z ≤ E
    · have ho := t.cost hm hs hc (by
        have := Nat.mul_le_mul_right E (show 2 ≤ h+2*d+2 by omega)
        omega) hI hJ ha hl
      have hu := Nat.mul_le_mul_left h (show F+(n+b) ≤ E+(F+(n+b)-E) by omega)
      rw [mul_add,mul_add h E] at hu
      omega
    push Not at hl
    obtain ⟨z,hz,hz'⟩ := hl
    have hmem := (hw z hz).resolve_left (by omega)
    obtain ⟨_,tr,_⟩ := t 0 (by omega)
    have hk := (order_le_degree (border B) z).trans_eq tr.monic.border_degree
    have hbk := hb z
    generalize hu : (border B).rootMultiplicity z = k at hk hz hbk
    rcases hk.eq_or_lt with rfl | hlt
    · have ho := (t.order hm hs hc (by
        have := Nat.mul_le_mul_right E (show h+2*d+1 ≤ h+2*d+2 by omega)
        omega) hI hJ ha).linear hm hbk hbn
      have := Nat.mul_le_mul_right b (Finset.card_pos.mpr (show S.Nonempty from ⟨z,hmem⟩))
      change 1*b ≤ S.card*b at this
      rw [one_mul] at this
      omega
    obtain ⟨l,hml⟩ := Nat.exists_eq_add_of_le hlt.le
    subst m
    obtain ⟨p,q,j,r,v,w,x,y,D,G,A,H,hp,hj,td,tg,_,hg,hdiv,ha',hb'⟩ :=
      t.select_factor hz (by omega) hu (by omega) hI hJ ha
    have hgo (a : K) := rootMultiplicity_le_rootMultiplicity_of_dvd
      tr.monic.border_monic.ne_zero hdiv a
    have h₁ := (td.order hz hs (less_count hc (by omega))
      (by have := Nat.mul_le_mul_right E (show p+2*d+1 ≤ h+2*d+2 by omega); omega)
      (fun a => hI (v a)) (fun a => hJ (w a)) ha').linear hz hbk hbn
    have h₂ : q*(n+b)+q*F ≤ q*E+r+(S.erase z).card*b := by
      apply ih l (by omega) tg (by omega) (less_count hc (by omega)) (by
        have := Nat.mul_le_mul_right E (show q+2*d+2 ≤ h+2*d+2 by omega)
        omega) (fun a => hI (x a)) (fun a => hJ (y a)) hb'
      · exact fun a => (Nat.mul_le_mul_left n (hgo a)).trans (hb a)
      intro a ha
      apply (hw a (lt_of_lt_of_le ha (hgo a))).imp_right
      exact fun ht => Finset.mem_erase.mpr ⟨by
        rintro rfl; rw [rootMultiplicity_eq_zero hg] at ha; omega,ht⟩
    rw [← hp,add_mul,add_mul p q F,add_mul p q E,← Finset.card_erase_add_one hmem,
      add_mul (S.erase z).card,one_mul]
    omega

end J2.Minors
