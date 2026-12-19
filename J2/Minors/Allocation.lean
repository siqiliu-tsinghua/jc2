module

public import J2.Minors.Bound
public import J2.Residue.Passage

/-! # Equality and the integral distribution of rows among poles -/

@[expose] public section
noncomputable section
namespace J2.Minors
open Polynomial Matrix Residue Hankel Moment

variable {K : Type*} [Field K] {P Q B D : Plane K}
  {h i j m N d k l E F a b n : ℕ} {c : ℤ} {z : K}
  {I J U V : Fin h → ℕ} {M L : ℕ → K[X]} {p q : ℕ}

theorem Order.proportional (hk : 0 < k) (hl : 0 < l) (he : 0 < E)
    (hu : Order k E F p i) (hv : Order l E F q j)
    (ht : ((↑(p+q:ℕ):ℤ)*E+↑(i+j:ℕ)-↑(p+q:ℕ)*F)*↑(k+l:ℕ) ≤
      (↑(p+q:ℕ):ℤ)*↑(p+q:ℕ)*E) : k+l ∣ (p+q)*k := by
  unfold Order at *
  push_cast at ht
  have h₀ : ((p:ℤ)*l-q*k)^2*E ≤ 0 := by
    linear_combination ((k:ℤ)+l)*l*hu + ((k:ℤ)+l)*k*hv + (k:ℤ)*l*ht
  have hh : (p:ℤ)*l = q*k := sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
    (nonpos_of_mul_nonpos_left h₀ (Int.natCast_pos.mpr he)) (sq_nonneg _)))
  refine ⟨p,?_⟩
  have hx : p*l = q*k := by exact_mod_cast hh
  rw [add_mul,← hx,mul_comm _ p,mul_add]

theorem Table.select_factor (t : Table P Q B (k+l) N d M) (hk : 0 < k) (hl : 0 < l)
    (hz : (border B).rootMultiplicity z = k) (hi : i < N)
    (hI : ∀ r, I r ≤ d) (hJ : ∀ s, J s ≤ d) (ha : (block M I J).det.coeff i ≠ 0) :
    ∃ (p q j n : ℕ) (r s : Fin p → Fin h) (w x : Fin q → Fin h) (D G : Plane K) (A H : ℕ → K[X]),
      p+q = h ∧ j+n = i ∧ Table P Q D k N d A ∧ Table P Q G l N d H ∧
      border D = (X-C z)^k ∧ (border G).eval z ≠ 0 ∧ border G ∣ border B ∧
      (block A (I ∘ r) (J ∘ s)).det.coeff j ≠ 0 ∧
      (block H (I ∘ w) (J ∘ x)).det.coeff n ≠ 0 := by
  obtain ⟨_,tr,_⟩ := t 0 (by omega)
  have hm := tr.monic.border_monic
  have hd := tr.monic.border_degree
  obtain ⟨v,hv,hn⟩ := order_factor hm.ne_zero z
  rw [hz] at hv
  have hu := (monic_X_sub_C z).pow k
  have hv' := hu.of_mul_monic_left (hv ▸ hm)
  rw [hv,hu.natDegree_mul hv',natDegree_pow,natDegree_X_sub_C] at hd
  obtain ⟨D,G,A,H,td,tg,ea,eb,hsum⟩ :=
    t.group hk hl hu (by simp) hv' (by omega) hv (coprime_linear hn).pow_left (by omega)
  have hsum' (r s) : X^N ∣ block M I J r s-(block A I J+block H I J) r s :=
    hsum (I r+J s) (by specialize hI r; specialize hJ s; omega)
  rw [coeff_congr hsum' hi] at ha
  obtain ⟨p,q,j,n,r,s,w,x,hp,hj,ha,hb⟩ := split ha
  exact ⟨p,q,j,n,r,s,w,x,D,G,A,H,hp,hj,td,tg,ea,by rwa [eb],by rw [eb,hv]; exact dvd_mul_left _ _,ha,hb⟩

theorem Table.select (t : Table P Q B (k+l) N d M) (hk : 0 < k) (hl : 0 < l)
    (hz : (border B).rootMultiplicity z = k) (hi : i < N)
    (hI : ∀ r, I r ≤ d) (hJ : ∀ s, J s ≤ d) (ha : (block M I J).det.coeff i ≠ 0) :
    ∃ (p q j n : ℕ) (r s : Fin p → Fin h) (w x : Fin q → Fin h) (D G : Plane K) (A H : ℕ → K[X]),
      p+q = h ∧ j+n = i ∧ Table P Q D k N d A ∧ Table P Q G l N d H ∧
      border D = (X-C z)^k ∧ (border G).eval z ≠ 0 ∧
      (block A (I ∘ r) (J ∘ s)).det.coeff j ≠ 0 ∧
      (block H (I ∘ w) (J ∘ x)).det.coeff n ≠ 0 := by
  obtain ⟨p,q,j,n,r,s,w,x,D,G,A,H,hp,hj,td,tg,ea,eb,_,ha,hb⟩ :=
    t.select_factor hk hl hz hi hI hJ ha
  exact ⟨p,q,j,n,r,s,w,x,D,G,A,H,hp,hj,td,tg,ea,eb,ha,hb⟩

variable [CharZero K] [IsAlgClosed K]

/-- At equality the number of rows assigned to a root is proportional to
its multiplicity. This is an integer restriction at every proper split. -/
theorem Table.allocation (t : Table P Q B m N d M)
    (hs : Ratio P Q E F c) (hc : c*m ≤ E) (hi : i+(h+2*d+1)*E < N)
    (hI : ∀ r, I r ≤ d) (hJ : ∀ s, J s ≤ d) (ha : (block M I J).det.coeff i ≠ 0)
    (he : 0 < E) (ht : ((h:ℤ)*E+i-h*F)*m ≤ (h:ℤ)*h*E) (z : K) :
    m ∣ h*(border B).rootMultiplicity z := by
  obtain ⟨R,tr,_⟩ := t 0 (by omega)
  have hl := (order_le_degree (border B) z).trans_eq tr.monic.border_degree
  generalize hz : (border B).rootMultiplicity z = k at hl ⊢
  rcases hl.eq_or_lt with rfl|hl
  · exact dvd_mul_left _ _
  by_cases hk : k = 0
  · simp [hk]
  obtain ⟨l,hml⟩ := Nat.exists_eq_add_of_le hl.le
  subst m
  obtain ⟨p,q,j,n,r,s,w,x,D,G,A,H,hp,hj,td,tg,_,_,ha',hb'⟩ :=
    t.select (by omega) (by omega) hz (by omega) hI hJ ha
  have h₁ := td.order (by omega) hs (less_count hc (by omega))
    (by have := Nat.mul_le_mul_right E (show p+2*d+1 ≤ h+2*d+1 by omega); omega)
    (fun a => hI (r a)) (fun a => hJ (s a)) ha'
  have h₂ := tg.order (by omega) hs (less_count hc (by omega))
    (by have := Nat.mul_le_mul_right E (show q+2*d+1 ≤ h+2*d+1 by omega); omega)
    (fun a => hI (w a)) (fun a => hJ (x a)) hb'
  rw [← hp,← hj] at ht
  rw [← hp]
  exact h₁.proportional (by omega) (by omega) he h₂ ht

/-- Before the zero-height endpoint, equality propagates through every
change of scale. The same divisibility therefore holds in its initial column. -/
theorem Table.allocation_at (t : Table P Q B m N d M) (hm : 0 < m)
    (he : border B = X^m)
    (hs : Ratio P Q E F c) (hc : c*m ≤ E) (hi : i+(h+2*d+1)*E < N)
    (hI : ∀ r, I r ≤ d) (hJ : ∀ s, J s ≤ d) (ha : (block M I J).det.coeff i ≠ 0)
    (ht : ((h:ℤ)*E+i-h*F)*m ≤ (h:ℤ)*h*E)
    (h₁ : 0 < a) (h₂ : 0 < b) (hl : a*m < b*E)
    (hw : Bound (inward a b) P (-((a:ℤ)*m))) (z : K) :
    m ∣ h*(faceCol (inward a b) (-((a:ℤ)*m)) P).rootMultiplicity z := by
  obtain ⟨hl',hprec⟩ := budget hm h₂ hl.le hi
  obtain ⟨L,t',hz⟩ := t.zoom hm he h₁ h₂ hw hl'
  obtain ⟨j,hj,hn⟩ := moved hz hI hJ h₂ ha
  have hN := hprec j (by omega)
  obtain ⟨_,tr,_⟩ := t 0 (by omega)
  have hp := tr.starts hm he (by omega)
  have hd := hp.column_degree h₁ h₂ hw
  have hnz : border (reindex (inward a b) (-((a:ℤ)*m)) 1 P) ≠ 0 := fun h₀ => by rw [h₀,natDegree_zero] at hd; omega
  have ht' : ((h:ℤ)*↑(b*E-a*m:ℕ)+j-h*↑(b*F:ℕ))*m ≤ (h:ℤ)*h*↑(b*E-a*m:ℕ) := by
    have hg : (h:ℤ)*h ≤ h+↑((∑ r, I r)+(∑ s, J s):ℕ) := by
      exact_mod_cast (show h*h ≤ h+((∑ r, I r)+(∑ s, J s)) by rw [← add_assoc]; exact gaps ha)
    have hj' := congrArg (Nat.cast : ℕ → ℤ) hj
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub hm,Nat.cast_one] at hj'
    rw [Nat.cast_add] at hg
    rw [Nat.cast_sub hl.le,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul]
    linear_combination (b:ℤ)*ht - (m:ℤ)*hj' + (m:ℤ)*a*hg
  have hdv := t'.allocation (hs.change hp hm hc hl.le hw) (shift_excess hc hl.le)
    hN hI hJ hn (by omega) ht' z
  obtain ⟨_,tr',_⟩ := t' 0 (by omega)
  rw [tr'.full_order (by omega) hnz hd,hw.border_reindex] at hdv
  exact hdv

end J2.Minors
