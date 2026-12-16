module

public import J2.Minors.Scale

/-! # Joining the order bounds at coprime factors -/

@[expose] public section
noncomputable section
namespace J2.Minors
open Polynomial Matrix Residue Hankel Moment

variable {K : Type*} [Field K] {P Q B D : Plane K}
  {h i j m N d k l E F a b n : ℕ} {c : ℤ} {z : K}
  {I J U V : Fin h → ℕ} {M L : ℕ → K[X]}
    {p q r s : ℕ}

/-- The homogeneous order inequality for a minor with h rows. -/
def Order (m E F h i : ℕ) : Prop :=
  (h:ℤ)*h*E ≤ ((h:ℤ)*E+i-h*F)*m

theorem Order.merge (hk : 0 < k) (hl : 0 < l)
    (hu : Order k E F p i) (hv : Order l E F q j) : Order (k+l) E F (p+q) (i+j) := by
  unfold Order at *
  push_cast
  apply le_of_mul_le_mul_left _ (show (0:ℤ) < (k:ℤ)*l by positivity)
  have hd := mul_nonneg (sq_nonneg ((p:ℤ)*l-q*k)) (Int.natCast_nonneg E)
  linear_combination ((k:ℤ)+l)*l*hu + ((k:ℤ)+l)*k*hv + hd

theorem Table.group {u v : K[X]} (t : Table P Q B (k+l) N d M)
    (hk : 0 < k) (hl : 0 < l)
    (hp : u.Monic) (hpd : u.natDegree = k) (hq : v.Monic) (hqd : v.natDegree = l)
    (he : border B = u*v) (hc : IsCoprime u v) (hn : 0 < N) :
    ∃ D G A H, Table P Q D k N d A ∧ Table P Q G l N d H ∧
      border D = u ∧ border G = v ∧ ∀ j ≤ 2*d, X^N ∣ M j-(A j+H j) := by
  obtain ⟨D,G,_,_,td,tg,hd,hg,_⟩ :=
    (t 0 (by omega)).split hk hl hp hpd hq hqd he hc hn
  have h (j) (hj : j ≤ 2*d) : ∃ f g, Read P (y K^j*Q) D k N f ∧
      Read P (y K^j*Q) G l N g ∧ X^N ∣ M j-(f+g) := by
    obtain ⟨_,_,f,g,hf,ht,ha,hb,hs⟩ := (t j hj).split hk hl hp hpd hq hqd he hc hn
    exact ⟨f,g,hf.swap td (ha.trans hd.symm),ht.swap tg (hb.trans hg.symm),hs⟩
  choose! A H hh using h
  exact ⟨D,G,A,H,fun j hj => (hh j hj).1,fun j hj => (hh j hj).2.1,hd,hg,
    fun j hj => (hh j hj).2.2⟩

theorem det_dvd {A : Matrix (Fin h) (Fin h) K[X]} (he : ∀ r s, X^n ∣ A r s) :
    X^(h*n) ∣ A.det := by
  choose W hw using he
  have e : A = (X^n : K[X]) • Matrix.of W := by
    exact Matrix.ext fun r s => hw r s
  rw [e,det_smul,← pow_mul,Fintype.card_fin,mul_comm n]
  exact dvd_mul_right _ _

theorem Table.endpoint [CharZero K] [IsAlgClosed K] (t : Table P Q B m N d M) (hm : 0 < m)
    (hs : Ratio P Q 0 F c) (hc : c*m ≤ (0:ℤ)) (hi : i < N)
    (hI : ∀ r, I r ≤ d) (hJ : ∀ s, J s ≤ d) (ha : (block M I J).det.coeff i ≠ 0) :
    Order m 0 F h i := by
  have hd : X^(h*min F N) ∣ (block M I J).det := by
    apply det_dvd
    intro r s
    apply X_pow_dvd_iff.mpr
    intro j hj
    by_contra hn
    have het := t (I r+J s) (by specialize hI r; specialize hJ s; omega)
    have ht := het.weight hm (hs.multiply _) (by simpa using hc) (i := j) (by omega) hn
    simp only [Nat.cast_zero,zero_add] at ht
    exact (mul_neg_of_neg_of_pos (by omega : (j:ℤ)-F < 0) (Int.natCast_pos.mpr hm)).not_ge ht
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
def Valid (K : Type*) [Field K] (d m : ℕ) : Prop :=
  ∀ {P Q B : Plane K} {M : ℕ → K[X]} {E F N h i : ℕ} {I J : Fin h → ℕ} {c : ℤ},
    Table P Q B m N d M → 0 < m → Ratio P Q E F c → c*m ≤ E →
    i+(h+2*d+1)*E < N → (∀ r, I r ≤ d) → (∀ s, J s ≤ d) →
    (block M I J).det.coeff i ≠ 0 → Order m E F h i

theorem Table.pure (smaller : ∀ k < m, Valid K d k)
    (t : Table P Q B m N d M) (hm : 0 < m)
    (hs : Ratio P Q E F c) (hc : c*m ≤ E) (hi : i+(h+2*d+1)*E < N)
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

end J2.Minors
