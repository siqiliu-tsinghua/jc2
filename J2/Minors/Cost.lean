module

public import J2.Minors.Allocation

/-! # Complementary minors supported at small roots -/

@[expose] public section
noncomputable section
namespace J2.Minors
open Polynomial Matrix Residue Hankel Moment

variable {K : Type*} [Field K] {P Q B D : Plane K}
  {h i j m N d k l E F a b n : ℕ} {c : ℤ} {z : K}
  {I J U V : Fin h → ℕ} {M L : ℕ → K[X]}

variable [CharZero K] [IsAlgClosed K]

/-- A linear estimate for a union of small poles, using the largest
individual multiplicity instead of the total size of the group. -/
theorem Table.cost_with_rounding (t : Table P Q B m N d M) (hm : 0 < m)
    (hs : Ratio P Q E F c) (hc : c*m ≤ E) (hi : i+2*E < N)
    (hI : ∀ r, I r ≤ d) (hJ : ∀ s, J s ≤ d) (ha : (block M I J).det.coeff i ≠ 0)
    (hl : ∀ z, 0 < (border B).rootMultiplicity z → n*(border P).rootMultiplicity z ≤
      E + ((border P).rootMultiplicity z - 1)) :
    h*(F+n-E) ≤ i := by
  have hd : X^(h*min (F+n-E) (i+1)) ∣ (block M I J).det := by
    apply det_dvd
    intro r s
    apply X_pow_dvd_iff.mpr
    intro j hj
    change (M (I r+J s)).coeff j = 0
    obtain ⟨R,tr,hr⟩ := t (I r+J s) (by specialize hI r; specialize hJ s; omega)
    rw [← hr,slice_coeff]
    by_contra hn
    obtain ⟨z,k,D,W,hk,hkm,hb,hp,hw,he,hn⟩ := tr.local_pole hm (by omega : j < N) hn
    have hle := Moment.Ratio.weight hw hk he (by omega : j+2*E < N) hn
      ((hs.multiply _).centered z) (less_count hc hkm)
    have ht := hl z (by omega)
    rw [hp] at ht
    have hlt : ((E:ℤ)+j-F)*k ≤ ((n:ℤ)-1)*k :=
      mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)
    rw [sub_mul (n:ℤ),one_mul] at hlt
    have ht' : (n:ℤ)*k ≤ (E:ℤ)+↑(k-1 : ℕ) := by exact_mod_cast ht
    omega
  have hle : h*min (F+n-E) (i+1) ≤ i := le_of_not_gt fun ht => ha (X_pow_dvd_iff.mp hd _ ht)
  rcases le_total (F+n-E) (i+1) with h|g
  · rwa [min_eq_left h] at hle
  rw [min_eq_right g] at hle
  by_cases h₀ : h = 0
  · simp [h₀]
  have := Nat.le_mul_of_pos_left (i+1) (Nat.pos_of_ne_zero h₀)
  omega

/-- A linear estimate for a union of small poles, using the largest
individual multiplicity instead of the total size of the group. -/
theorem Table.cost (t : Table P Q B m N d M) (hm : 0 < m)
    (hs : Ratio P Q E F c) (hc : c*m ≤ E) (hi : i+2*E < N)
    (hI : ∀ r, I r ≤ d) (hJ : ∀ s, J s ≤ d) (ha : (block M I J).det.coeff i ≠ 0)
    (hl : ∀ z, 0 < (border B).rootMultiplicity z → n*(border P).rootMultiplicity z ≤ E) :
    h*(F+n-E) ≤ i := by
  apply t.cost_with_rounding hm hs hc hi hI hJ ha
  exact fun z hz => (hl z hz).trans (Nat.le_add_right ..)

/-- When the light poles cost at least the last increment 2h−1, equality
is attained on the main pole. In a tie one row may come from elsewhere. -/
theorem Table.concentrate (t : Table P Q B (k+l) N d M) (hk : 0 < k) (hl : 0 < l)
    (hs : Ratio P Q k F c) (hc : c*↑(k+l:ℕ) ≤ k) (hi : i+(h+2*d+2)*k < N)
    (hI : ∀ r, I r ≤ d) (hJ : ∀ s, J s ≤ d) (ha : (block M I J).det.coeff i ≠ 0)
    (ht : h*k+i ≤ h*F+h*h) (hz : (border B).rootMultiplicity 0 = k)
    (hn : 2*h ≤ n+1) (hw : ∀ z, z ≠ 0 → n*(border P).rootMultiplicity z ≤ k) :
    ∃ (p j : ℕ) (R S : Fin p → ℕ) (D : Plane K) (L : ℕ → K[X]),
      (p = h ∨ (p+1 = h ∧ 2*h = n+1)) ∧
      Table P Q D k N d L ∧ border D = X^k ∧ j+(p+2*d+1)*k < N ∧
      (∀ r, R r ≤ d) ∧ (∀ s, S s ≤ d) ∧ (block L R S).det.coeff j ≠ 0 ∧
      ((p:ℤ)*k+j-p*F)*k ≤ (p:ℤ)*p*k := by
  obtain ⟨p,q,j,r,v,w,x,y,D,G,A,H,hp,hj,td,tg,hd,hg,ha',hb'⟩ :=
    t.select hk hl hz (by omega) hI hJ ha
  have hi' : j+(p+2*d+1)*k < N := by
    have := Nat.mul_le_mul_right k (show p+2*d+1 ≤ h+2*d+2 by omega)
    omega
  have ho := td.order hk hs (less_count hc (by omega)) hi'
    (fun a => hI (v a)) (fun a => hJ (w a)) ha'
  have h₂ := tg.cost hl hs (less_count hc (by omega))
    (by have := Nat.mul_le_mul_right k (show 2 ≤ h+2*d+2 by omega); omega : r+2*k < N)
    (fun a => hI (x a)) (fun a => hJ (y a)) hb' (n := n) (fun z he => hw z
      (by rintro rfl; rw [rootMultiplicity_eq_zero hg] at he; omega))
  have h₃ : p*p+p*F ≤ p*k+j := by
    unfold Order at ho
    have := le_of_mul_le_mul_right ho (Int.natCast_pos.mpr hk)
    exact_mod_cast (show (p:ℤ)*p+p*F ≤ p*k+j by omega)
  have h₄ : q*F+q*n ≤ q*k+r := by
    have := Nat.mul_le_mul_left q (show F+n ≤ k+(F+n-k) by omega)
    rw [mul_add,mul_add] at this
    omega
  have h₅ : h*h ≤ p*p+q*n := by
    have hq : q = 0 ∨ 1 ≤ q := by omega
    rcases hq with hq|hq
    · rw [← hp,hq,add_zero,zero_mul,add_zero]
    rw [← hp] at hn ⊢
    nlinarith only [Nat.mul_le_mul_left q hn,Nat.mul_le_mul_left q hq]
  have he : h*h = p*p+q*n ∧ p*k+j ≤ p*F+p*p := by
    rw [← hp,← hj,add_mul,add_mul] at ht
    rw [← hp] at h₅ ⊢
    omega
  refine ⟨p,j,I ∘ v,J ∘ w,D,A,?_,td,by simpa using hd,hi',
    fun a => hI _,fun a => hJ _,ha',?_⟩
  · by_cases hq : q = 0
    · left; omega
    right
    have hh : q*n = q*(2*p+q) := by
      have ht' := he.1
      rw [← hp] at ht'
      nlinarith only [ht']
    have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) hh
    omega
  apply mul_le_mul_of_nonneg_right _ (Int.natCast_nonneg _)
  have hh : (p:ℤ)*k+j ≤ p*F+p*p := by exact_mod_cast he.2
  omega

end J2.Minors
