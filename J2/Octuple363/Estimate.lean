module

public import J2.Octuple363.Packet
public import J2.Minors.Reflect

/-! # Degree estimate for the mixed moment determinants -/

@[expose] public section
noncomputable section
namespace J2.Octuple363
open Polynomial
open scoped Classical

open Residue Matrix Minors Hankel
variable {K : Type*} [Field K] {P Q B D : Plane K}
  {h i j m N d k l E F a b n : ℕ} {c : ℤ} {z : K}
  {I J U V : Fin h → ℕ} {M L : ℕ → K[X]}
    {γ : ℕ} {R : Plane K}


/- The proof follows the multiplicity and degree descent of Minors.Bound.
Only the regularity and the zoom rule depend on the choice of numerator. -/
private theorem endpoint [CharZero K] (t : Minors.Table P Q B m N d M) (hm : 0 < m)
    (hs : Packet P Q 0 F c) (hc : c*m ≤ (0:ℤ)) (hi : i < N)
    (hI : ∀ r, I r ≤ d) (hJ : ∀ s, J s ≤ d) (ha : (block M I J).det.coeff i ≠ 0) :
    Order m 0 F h i := by
  have hd : X^(h*min F N) ∣ (block M I J).det := by
    apply det_dvd
    intro r s
    apply X_pow_dvd_iff.mpr
    intro j hj
    by_contra hn
    have het := t (I r+J s) (by specialize hI r; specialize hJ s; omega)
    obtain ⟨R,hr,hR⟩ := het
    change (M (I r + J s)).coeff j ≠ 0 at hn
    rw [← hR,slice_coeff] at hn
    have hc' := less_count hc hm
    rw [Nat.cast_one,mul_one] at hc'
    exact hn (hr.cancel (by omega) (dvd_mul_of_dvd_right
      ((pow_dvd_pow _ (by omega : j+1 ≤ F)).trans
        (hs.regular hc' (hr.degree hm (by omega)))) _))
  have hle : h*min F N ≤ i := le_of_not_gt fun ht => ha (X_pow_dvd_iff.mp hd _ ht)
  have hle' : h*F ≤ i := by
    rcases le_total F N with h|hg
    · rwa [min_eq_left h] at hle
    rw [min_eq_right hg] at hle
    by_cases h₀ : h = 0
    · simp [h₀]
    have := Nat.le_mul_of_pos_left N (Nat.pos_of_ne_zero h₀)
    omega
  simp only [Order,Nat.cast_zero,mul_zero,zero_add]
  exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hle')) (Int.natCast_nonneg _)

/-- Universal assertion at one local multiplicity. It quantifies over the
order of the minor as well, including the empty minor used in splitting. -/
private def Adequate (K : Type*) [Field K] (d m : ℕ) : Prop :=
  ∀ {P Q B : Plane K} {M : ℕ → K[X]} {E F N h i : ℕ} {I J : Fin h → ℕ} {c : ℤ},
    Minors.Table P Q B m N d M → 0 < m → Packet P Q E F c → c*m ≤ E →
    i+(h+2*d+1)*E < N → (∀ r, I r ≤ d) → (∀ s, J s ≤ d) →
    (block M I J).det.coeff i ≠ 0 → Order m E F h i

private theorem single (smaller : ∀ k < m, Adequate K d k)
    (t : Minors.Table P Q B m N d M) (hm : 0 < m)
    (hs : Packet P Q E F c) (hc : c*m ≤ E) (hi : i+(h+2*d+1)*E < N)
    (hI : ∀ r, I r ≤ d) (hJ : ∀ s, J s ≤ d)
    (ha : (block M I J).det.coeff i ≠ 0) (hn : ¬ Order m E F h i) [IsAlgClosed K] :
    ∃ z, border B = (X-C z)^m := by
  obtain ⟨R,tr,_⟩ := t 0 (by omega)
  rcases factor_or_pure hm tr.monic with e|⟨k,l,u,v,rfl,hk,hl,hu,hu',hv,hv',he,hcop⟩
  · exact e
  obtain ⟨D,G,A,H,td,tg,_,_,hsum⟩ :=
    t.group hk hl hu hu' hv hv' he hcop (by omega)
  have hsum' (r s) : X^N ∣ block M I J r s-(block A I J+block H I J) r s :=
    hsum (I r+J s) (by specialize hI r; specialize hJ s; omega)
  rw [coeff_congr hsum' (by omega : i < N)] at ha
  obtain ⟨p,q,a,b,r,s,w,x,rfl,rfl,ha,hb⟩ := split ha
  have hp := smaller k (by omega) (I := I ∘ r) (J := J ∘ s) (i := a)
    td hk hs (less_count hc (by omega))
    (by have := Nat.mul_le_mul_right E (show p+2*d+1 ≤ p+q+2*d+1 by omega); omega)
    (fun j => hI _) (fun j => hJ _) ha
  have hq := smaller l (by omega) (I := I ∘ w) (J := J ∘ x) (i := b)
    tg hl hs (less_count hc (by omega))
    (by have := Nat.mul_le_mul_right E (show q+2*d+1 ≤ p+q+2*d+1 by omega); omega)
    (fun j => hI _) (fun j => hJ _) hb
  exact (hn (hp.merge hk hl hq)).elim


variable [CharZero K] [IsAlgClosed K]

private theorem adequate (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] (d m : ℕ) :
    Adequate K d m := by
  induction m using Nat.strong_induction_on with
  | h m im =>
    intro P Q B M E F N h i I J c t hm hs hc hi hI hJ ha
    by_contra hn
    induction E using Nat.strong_induction_on generalizing P Q B M F N i I J c with
    | h E ie =>
      have hE : 0 < E := by
        by_contra! he
        obtain rfl : E = 0 := by omega
        exact hn (endpoint t hm hs (by simpa using hc) (by omega) hI hJ ha)
      obtain ⟨z,e⟩ := single im t hm hs hc hi hI hJ ha hn
      obtain ⟨R,S,hr,hj,ha'⟩ := translate hI hJ ha z
      have ht := t.centered hm z
      have he : border (center z B) = X^m := by
        rw [border_center,e,pow_comp,sub_comp,X_comp,C_comp,add_sub_cancel_right]
      obtain ⟨_,tr,_⟩ := ht 0 (by omega)
      have hp := tr.starts hm he (by omega)
      obtain ⟨a,b,hpa,hpb,hle,hw,hu⟩ := Residue.slope hp hm hE
      obtain ⟨hl,hprec⟩ := budget hm hpb hle hi
      obtain ⟨L,t',hzoom⟩ := ht.zoom hm he hpa hpb hw hl
      obtain ⟨j,hij,haj⟩ := moved hzoom hr hj hpb ha'
      have hi' := hprec j (by omega)
      have hn' := transfer hm hpb hle hn hij (by rw [← add_assoc]; exact gaps ha')
      have hs' := (hs.centered z).change hp hm hc hle hw
      have hc' := shift_excess hc hle
      have hlt : b*E-a*m < E := by
        rcases hle.eq_or_lt with h|h
        · omega
        obtain ⟨w,ew⟩ := single im t' hm hs' hc' hi' hr hj haj hn'
        obtain ⟨_,tw,_⟩ := t' 0 (by omega)
        obtain ⟨hcop,hwide⟩ := hu h
        have hb := integer_of_full hp hm hpa hpb hcop hwide hw (tw.order hm ew (by omega))
        rw [hb,one_mul]
        have := Nat.mul_pos hpa hm
        omega
      exact ie _ hlt t' hs' hc' hi' hr hj haj hn'


variable {T : ℕ → Plane K}

theorem ceiling (t : Residue.Table P Q R m n γ)
    (u : ∀ j, Residue.Table P (y K^j*Q) (T j) m (j+n) γ)
    (hm : 0 < m) (hw : k+(m-1)*γ = n*γ)
    (hs : Packet (invert γ m P) (invert γ n Q) E F c) (hc : c*m ≤ E)
    (hI : ∀ r, I r ≤ d) (hJ : ∀ s, J s ≤ d)
    (he : i+j = h*k+((∑ r, I r)+(∑ s, J s))*γ)
    (hh : ((h:ℤ)*E+j-h*F)*m < (h:ℤ)*h*E) : (block (forward T m) I J).det.coeff i = 0 := by
  have heq := mirror u hw I J
  rw [← he] at heq
  have he' := congrArg (fun f : K[X] => f.coeff j) heq
  simp only [coeff_reflect,revAt_le (Nat.le_add_left j i),Nat.add_sub_cancel] at he'
  rw [he']
  by_contra hn
  exact hh.not_ge (adequate K d m (reverse_table (N := j+(h+2*d+1)*E+1) t u) hm hs hc
    (Nat.lt_succ_self _) hI hJ hn)

/-- The same order estimate applies to a numerator which combines several powers. -/
theorem packet_order (t : Minors.Table P Q B m N d M) (hm : 0 < m)
    (hs : Packet P Q E F c) (hc : c*m ≤ E) (hi : i+(h+2*d+1)*E < N)
    (hI : ∀ r, I r ≤ d) (hJ : ∀ s, J s ≤ d) (ha : (block M I J).det.coeff i ≠ 0) :
    Order m E F h i :=
  adequate K d m t hm hs hc hi hI hJ ha

end J2.Octuple363
