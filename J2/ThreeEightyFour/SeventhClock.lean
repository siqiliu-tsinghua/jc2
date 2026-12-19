module

public import J2.ThreeEightyFour.Sixteenths
public import J2.Poles.Cancel

/-! # Interpolation at double and quadruple roots on columns of degree 4t -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Sixteenths
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {f g S D U V R : K[X]} {z J β : K} {t : ℕ}

omit [IsAlgClosed K] in
theorem clock_factor (hs : Clock (t+3) (4*t) f S 1) (hz : 0 < f.rootMultiplicity z) :
    ∃ A : K[X], S = (X-C z)*A ∧ (((t+3:ℕ):K)*(f.rootMultiplicity z:K)-(4*t:ℕ))*A.eval z = 1 := by
  obtain ⟨hr,he⟩ := hs.at_root ((rootMultiplicity_pos hs.nz).mp hz)
  obtain ⟨A,ha⟩ := dvd_iff_isRoot.mpr hr
  refine ⟨A,ha,?_⟩
  rw [ha] at he
  simpa using he

omit [IsAlgClosed K] in
theorem match_heavy (hs : Clock (t+3) (4*t) f S 1) (hz : f.rootMultiplicity z = 4)
    (hd : (X-C z)^29 ∣ D) (he : amplitude D 29 z = β*amplitude f 4 z^7) :
    (X-C z)^30 ∣ D-C (12*β)*S*f^7 := by
  obtain ⟨U,hu⟩ := hd
  obtain ⟨A,ha,hz'⟩ := clock_factor hs (by omega : 0 < f.rootMultiplicity z)
  obtain ⟨B,hb,_⟩ := order_factor hs.nz z
  rw [hz] at hb hz'
  rw [amplitude_factor hu,amplitude_factor hb] at he
  have h₁ : (12:K)*A.eval z = 1 := by
    push_cast at hz'
    linear_combination hz'
  have hv : X-C z ∣ U-C (12*β)*A*B^7 := by
    apply dvd_iff_isRoot.mpr
    rw [IsRoot,eval_sub,eval_mul,eval_mul,eval_C,eval_pow,he]
    linear_combination -β*B.eval z^7*h₁
  rw [show D-C (12*β)*S*f^7 = (X-C z)^29*(U-C (12*β)*A*B^7) by rw [hu,ha,hb]; ring,
    show 30 = 29+1 by decide,pow_succ]
  exact mul_dvd_mul_left _ hv

/-- Matching one value at each light root and a first derivative at
each heavy root costs 30t orders after multiplication by f^7. -/
theorem clock_conflict (ht : 3 < t) (hs : Clock (t+3) (4*t) f S 1) (hg : g.Monic) (dg : g.natDegree = 2*t)
    (hf : f = g^2) (h₀ : f.rootMultiplicity 0 = 2)
    (hm : ∀ z : K, f.rootMultiplicity z ≤ 4)
    (hβ : β ≠ 0) (hd : D.natDegree ≤ 29*t+3)
    (hl : ∀ z : K, f.rootMultiplicity z = 2 → (X-C z)^16 ∣ D)
    (hh : ∀ z : K, f.rootMultiplicity z = 4 →
      (X-C z)^29 ∣ D ∧ amplitude D 29 z = β*amplitude f 4 z^7) : False := by
  have df : f.natDegree = 4*t := by rw [hf,natDegree_pow,dg];omega
  have ds : S.natDegree ≤ t+3 := by
    by_contra! hn
    have h := hs.degree (by omega) (by omega)
    rw [df,mul_comm (t+3)] at h
    exact hn.ne (Nat.eq_of_mul_eq_mul_left (by omega) h)
  have he : D = C (12*β)*S*f^7 := by
    by_contra hn
    have hn' := sub_ne_zero.mpr hn
    have hv : g^15 ∣ D-C (12*β)*S*f^7 := by
      apply GD.dvd_of_orders (hg.pow 15).ne_zero
      intro z
      rw [order_pow hg.ne_zero]
      have ho : f.rootMultiplicity z = 2*g.rootMultiplicity z := by
        rw [hf,order_pow hg.ne_zero]
      have := hm z
      rcases (show g.rootMultiplicity z = 0 ∨ g.rootMultiplicity z = 1 ∨
          g.rootMultiplicity z = 2 by omega) with h|h|h
      · omega
      · have hz : f.rootMultiplicity z = 2 := by omega
        rw [h,mul_one,le_rootMultiplicity_iff hn']
        obtain ⟨A,ha,_⟩ := clock_factor hs (by omega : 0 < f.rootMultiplicity z)
        obtain ⟨B,hb,_⟩ := order_factor hs.nz z
        rw [hz] at hb
        refine dvd_sub ((pow_dvd_pow _ (by decide : 15 ≤ 16)).trans (hl z hz)) ?_
        exact ⟨C (12*β)*A*B^7,by rw [ha,hb];ring⟩
      have hz : f.rootMultiplicity z = 4 := by omega
      rw [h,le_rootMultiplicity_iff hn']
      exact match_heavy hs hz (hh z hz).1 (hh z hz).2
    have hu : (C (12*β)*S*f^7).natDegree ≤ 29*t+3 := by
      apply natDegree_mul_le.trans
      have := (natDegree_C_mul_le (a := 12*β) (f := S)).trans ds
      rw [natDegree_pow,df]
      omega
    have hx := natDegree_le_of_dvd hv hn'
    rw [natDegree_pow,dg] at hx
    exact (by omega : ¬ 15*(2*t) ≤ 29*t+3) (hx.trans (natDegree_sub_le .. |>.trans (max_le hd hu)))
  obtain ⟨A,ha,ha'⟩ := clock_factor hs (by omega : 0 < f.rootMultiplicity 0)
  obtain ⟨B,hb,hb'⟩ := order_factor hs.nz 0
  rw [h₀] at ha' hb
  have hd' := hl 0 h₀
  have hv : X-C (0:K) ∣ C (12*β)*A*B^7 := by
    apply (mul_dvd_mul_iff_left (pow_ne_zero 15 (X_sub_C_ne_zero (0:K)))).mp
    rw [← pow_succ,show (X-C (0:K))^15*(C (12*β)*A*B^7) = D by rw [he,ha,hb];ring]
    exact hd'
  have hv' := dvd_iff_isRoot.mp hv
  have ha₀ := right_ne_zero_of_mul (ha'.trans_ne one_ne_zero)
  rw [IsRoot,eval_mul,eval_mul,eval_pow,eval_C] at hv'
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hβ) ha₀)
    (pow_ne_zero _ hb')) hv'

end J2.ThreeEightyFour.Sixteenths
