module

public import J2.Minors.Cost

/-! # Counting sites at the minimum order of an exterior minor -/

@[expose] public section
noncomputable section
namespace J2.Minors
open Polynomial Matrix Residue Hankel Moment
open scoped Classical

variable {K : Type*} [Field K] {P Q B : Plane K}
    {h i m N d k l E F n : ℕ} {c : ℤ} {I J : Fin h → ℕ} {M : ℕ → K[X]}

private theorem Order.minimum (ho : Order k E F h i) (hk : 0 < k) (he : n*k ≤ E) :
    h*h*n+h*F ≤ h*E+i := by
  unfold Order at ho
  have hv : (h:ℤ)*h*n ≤ (h:ℤ)*E+i-h*F := by
    apply le_of_mul_le_mul_right _ (Int.natCast_pos.mpr hk)
    rw [mul_assoc _ (n:ℤ)]
    exact (mul_le_mul_of_nonneg_left (by exact_mod_cast he : (n:ℤ)*k ≤ E)
      (by positivity : (0:ℤ) ≤ h*h)).trans ho
  exact_mod_cast (show (h:ℤ)*h*n+h*F ≤ (h:ℤ)*E+i by omega)

variable [CharZero K] [IsAlgClosed K]

/-- A minor attaining the common first-row lower bound must use a distinct
maximal pole for every row. The allowed set may contain additional points. -/
theorem Table.capacity {S : Finset K} (t : Table P Q B m N d M)
    (hm : 0 < m) (hn : 0 < n) (hs : Ratio P Q E F c) (hc : c*m ≤ E)
    (hi : i+(h+2*d+2)*E < N) (hI : ∀ r, I r ≤ d) (hJ : ∀ s, J s ≤ d)
    (ha : (block M I J).det.coeff i ≠ 0) (ht : h*E+i ≤ h*F+h*n)
    (he : ∀ z, n*(border P).rootMultiplicity z ≤ E)
    (hb : ∀ z, n*(border B).rootMultiplicity z ≤ E)
    (hw : ∀ z, 0 < (border B).rootMultiplicity z → E ≤ n*(border P).rootMultiplicity z →
      z ∈ S) : h ≤ S.card := by
  induction m using Nat.strong_induction_on generalizing B h i M S with
  | h m ih =>
    by_cases hzero : h = 0
    · omega
    have hex : ∃ z, 0 < (border B).rootMultiplicity z ∧ E ≤ n*(border P).rootMultiplicity z := by
      by_contra! hl
      have ho := t.cost_with_rounding hm hs hc (by
        have := Nat.mul_le_mul_right E (show 2 ≤ h+2*d+2 by omega)
        omega) hI hJ ha (n:=n+1) (by
          intro z hz
          have := hl z hz
          rw [add_mul,one_mul]
          omega)
      have hu := Nat.mul_le_mul_left h (show F+(n+1) ≤ E+(F+(n+1)-E) by omega)
      rw [mul_add,mul_add h n,mul_one,mul_add] at hu
      omega
    obtain ⟨z,hz,hz'⟩ := hex
    have hmem := hw z hz hz'
    obtain ⟨_,tr,_⟩ := t 0 (by omega)
    have hk := (order_le_degree (border B) z).trans_eq tr.monic.border_degree
    have hbk := hb z
    generalize hu : (border B).rootMultiplicity z = k at hk hz hbk
    rcases hk.eq_or_lt with rfl | hlt
    · have ho := (t.order hm hs hc (by
        have := Nat.mul_le_mul_right E (show h+2*d+1 ≤ h+2*d+2 by omega)
        omega) hI hJ ha).minimum hm hbk
      have hh := le_of_mul_le_mul_right (show h*h*n ≤ h*n by omega) hn
      have := Finset.card_pos.mpr (show S.Nonempty from ⟨z,hmem⟩)
      exact le_trans (le_of_mul_le_mul_left (by simpa using hh : h*h ≤ h*1) (by omega : 0 < h)) this
    obtain ⟨l,hml⟩ := Nat.exists_eq_add_of_le hlt.le
    subst m
    obtain ⟨p,q,j,r,v,w,x,y,D,G,A,H,hp,hj,td,tg,_,hg,hdiv,ha',hb'⟩ :=
      t.select_factor hz (by omega) hu (by omega) hI hJ ha
    have hgo (a : K) := rootMultiplicity_le_rootMultiplicity_of_dvd
      tr.monic.border_monic.ne_zero hdiv a
    have h₁ := (td.order hz hs (less_count hc (by omega))
      (by have := Nat.mul_le_mul_right E (show p+2*d+1 ≤ h+2*d+2 by omega); omega)
      (fun a => hI (v a)) (fun a => hJ (w a)) ha').minimum hz hbk
    have h₂ := tg.cost (by omega) hs (less_count hc (by omega))
      (by have := Nat.mul_le_mul_right E (show 2 ≤ h+2*d+2 by omega); omega : r+2*E < N)
      (fun a => hI (x a)) (fun a => hJ (y a)) hb' (n:=n) (fun z _ => he z)
    have h₃ : q*F+q*n ≤ q*E+r := by
      have := Nat.mul_le_mul_left q (show F+n ≤ E+(F+n-E) by omega)
      rw [mul_add,mul_add] at this
      omega
    rw [← hp,add_mul,add_mul p q F,add_mul p q n] at ht
    have h₄ := le_of_mul_le_mul_right (show p*p*n ≤ p*n by omega) hn
    have h₅ : p ≤ 1 := by
      by_cases hp : p = 0
      · omega
      exact le_of_mul_le_mul_left (by simpa using h₄ : p*p ≤ p*1) (by omega : 0 < p)
    have h₆ : p*p*n = p*n := by interval_cases p <;> simp
    have hq : q ≤ (S.erase z).card := by
      apply ih l (by omega) tg (by omega) (less_count hc (by omega)) (by
        have := Nat.mul_le_mul_right E (show q+2*d+2 ≤ h+2*d+2 by omega)
        omega) (fun a => hI (x a)) (fun a => hJ (y a)) hb' (by omega)
      · exact fun a => (Nat.mul_le_mul_left n (hgo a)).trans (hb a)
      · intro a ha he'
        exact Finset.mem_erase.mpr ⟨by rintro rfl; rw [rootMultiplicity_eq_zero hg] at ha; omega,
          hw a (lt_of_lt_of_le ha (hgo a)) he'⟩
    rw [Finset.card_erase_of_mem hmem] at hq
    have := Finset.card_pos.mpr (show S.Nonempty from ⟨z,hmem⟩)
    omega

end J2.Minors
