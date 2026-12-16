module

public import J2.MomentOrder.Group
public import J2.Residue.RationalSharp
public import J2.Residue.DoubleMoment
public import J2.Residue.PowerEquality

/-! # Separating local moments with independent powers of numerator and denominator -/

@[expose] public section
noncomputable section
namespace J2.MomentOrder
open Polynomial Residue Moment

variable {K : Type*} [Field K] {P Q R S : Plane K} {f g : K[X]}
    {m n k d p q i j N E F γ E' F' : ℕ} {c : ℤ} {v z : K}

open scoped Classical

variable [CharZero K] [IsAlgClosed K]

theorem quiet_reverse (t : Table P Q R m n γ)
    (hs : Ratio (invert γ m P) (invert γ n Q) E' F' c)
    (hm : 0 < m) (hγ : 0 < γ) (he : E+E' = m*γ) (hf : F+F' = n*γ)
    (hc : c*m ≤ E') (hi : i < N)
    (hw : ∀ j ≤ i, (∀ p < j, Quiet P Q N p) → Sparse P Q m N E F j) :
    Quiet P Q N i := by
  have hb := t.monic.border_monic
  have hd := t.monic.border_degree
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have hpast : ∀ p < i, Quiet P Q N p := fun p hp =>
      ih p hp (by omega) (fun j hj => hw j (by omega))
    obtain ⟨μ,d,hμ,hd',hcap⟩ := hw i le_rfl hpast
    refine isolate hm hi hb hd hμ hcap ?_
    intro p hp'
    have hlim : F*m+(p+1)*E < i*m+E*m := by
      have := hd'.resolve_left (by omega)
      exact lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right E hp') _) this
    rw [← vertical_X,← map_pow]
    refine reverse_test t hm hγ hs he hf hc (natDegree_X_pow p)
      (monic_X_pow _) hlim ?_
    intro q hq' j hj
    have hj' : j < i := by
      apply Nat.lt_of_mul_lt_mul_right (a := m)
      have := Nat.mul_le_mul_right E (show q+1 ≤ p+1 by omega)
      omega
    exact ⟨X^q,monic_X_pow _,natDegree_X_pow _,
      fun _ h => (hpast j hj').global hm (by omega) hb hd h⟩

omit [CharZero K] [IsAlgClosed K] in
theorem reverse_ratio (t : Table P Q R m n γ) (hm : 0 < m) (hγ : 0 < γ)
    (hs : Source P Q E F c) (hc : c ≤ (E:ℤ)+F)
    (he : E+E' = m*γ) (hf : F+F' = n*γ) (hc' : (γ-c)*m ≤ E')
    (hp : 0 < p) (q : ℕ) :
    ∃ S, Table (P^p) (Q^q) S (p*m) (n*q) γ ∧
      Ratio (invert γ (p*m) (P^p)) (invert γ (n*q) (Q^q)) (p*E') (F'*q) (γ-c) ∧
      (γ-c)*↑(p*m:ℕ) ≤ ↑(p*E':ℕ) := by
  have hh : Order (invert γ m P) (invert γ n Q) E' F' (γ-c) := by
    obtain ⟨u,hu⟩ := t.source hs hc he hf
    rw [Order,hu]
    exact dvd_mul_left _ _
  have hr := (hh.power q).denominator hp
  have hu : invert γ (p*m) (P^p) = (invert γ m P)^p := by
    rw [invert,invert,Nat.cast_mul,mul_assoc,t.first.reindex_pow]
  rw [← hu,← t.invert_power] at hr
  have hq : Bound (dir 1 γ) (Q^q) (↑(n*q:ℕ)*(γ:ℤ)) := by
    rw [Nat.cast_mul,mul_comm (n:ℤ),mul_assoc]
    exact t.second.pow q
  obtain ⟨S,u⟩ := table (t.monic.pow p) (Nat.mul_pos hp hm) hγ (level_pow t.first p) hq
  refine ⟨_,u,hr,?_⟩
  rw [Nat.cast_mul,Nat.cast_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left hc' (Int.natCast_nonneg p)

/-- The first moment whose residue survives is tested on the inverted
    table. Both powers can be chosen before doing the local estimates. -/
theorem quiet_ratio (t : Table P Q R m n γ) (hm : 0 < m) (hγ : 0 < γ)
    (hs : Source P Q E F c) (hc : c ≤ (E:ℤ)+F)
    (he : E+E' = m*γ) (hf : F+F' = n*γ) (hc' : (γ-c)*m ≤ E')
    (hp : 0 < p) (hi : i < N)
    (hw : ∀ j ≤ i, (∀ l < j, Quiet (P^p) (Q^q) N l) →
      Sparse (P^p) (Q^q) (p*m) N (p*E) (F*q) j) : Quiet (P^p) (Q^q) N i := by
  obtain ⟨_,u,hr,hc'⟩ := reverse_ratio t hm hγ hs hc he hf hc' hp q
  exact quiet_reverse u hr (Nat.mul_pos hp hm) hγ (by rw [← mul_add,he,mul_assoc])
    (by rw [← add_mul,hf]; ring) hc' hi hw

/-- Any monic weight below the first surviving degree can be used at the
    next index, without requiring enough rows for full separation there. -/
theorem ratio_test (t : Table P Q R m n γ) (hm : 0 < m) (hγ : 0 < γ)
    (hs : Source P Q E F c) (hc : c ≤ (E:ℤ)+F)
    (he : E+E' = m*γ) (hf : F+F' = n*γ) (hc' : (γ-c)*m ≤ E')
    (hp : 0 < p) (hi : i < N) (hd : f.natDegree = d) (hf' : f.Monic)
    (hlim : F*q*(p*m)+(d+1)*(p*E) < i*(p*m)+(p*E)*(p*m))
    (hw : ∀ j < i, Quiet (P^p) (Q^q) N j) :
    AtIndex (P^p) (vertical f*Q^q) (p*m) N i 0 := by
  obtain ⟨_,u,hr,hc'⟩ := reverse_ratio t hm hγ hs hc he hf hc' hp q
  refine reverse_test u (Nat.mul_pos hp hm) hγ hr (by rw [← mul_add,he,mul_assoc])
    (by rw [← add_mul,hf]; ring) hc' hd hf' hlim ?_
  intro w hw' j hj
  have hj' : j < i := by
    apply Nat.lt_of_mul_lt_mul_right (a := p*m)
    have := Nat.mul_le_mul_right (p*E) (show w+1 ≤ d+1 by omega)
    omega
  exact ⟨X^w,monic_X_pow _,natDegree_X_pow _,
    fun _ h => (hw j hj').global (Nat.mul_pos hp hm) (by omega)
      u.monic.border_monic u.monic.border_degree h⟩

open Poles

theorem ratio_light (hs : RationalSource P Q E F c) (hi : i+2*E < N)
    {l : ℕ} (hc : c*l ≤ E) (hh : ((E:ℤ)+i-F)*l < E) (hk : 0 < k) (hl : k ≤ l)
    {W : Plane K} (hv : Value P (W*Q) k N i v) : v = 0 := by
  obtain ⟨B,R,hr,hb,he⟩ := hv
  by_contra hn
  have ht := hr.rational_weight hk hb hi (he.trans_ne hn) (hs.multiply W) (less_count hc hl)
  rcases le_total ((E:ℤ)+i-F) 0 with hw|hw
  · have hx : (E:ℤ)+i-F = 0 := by
      by_contra he
      have := mul_neg_of_neg_of_pos (lt_of_le_of_ne hw he) (by omega : 0 < (k:ℤ))
      omega
    rw [hx,zero_mul] at ht hh
    omega
  exact hh.not_ge (ht.trans (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hl) hw))

theorem sparse_ratio {r w l a : ℕ} (hb : border P = f^r) (hn : f ≠ 0)
    (hr : 0 < r) (hs : RationalSource P Q E F c)
    (hcard : (group f k).card ≤ l) (hmass : ∀ t, f.rootMultiplicity t ≤ a ∨ f.rootMultiplicity t = k)
    (hi : w = 0 ∨ F*m+l*w*E < i*m+E*m) (ht : i+2*E < N)
    (hc : c*↑(r*a:ℕ) ≤ E) (hh : ((E:ℤ)+i-F)*↑(r*a:ℕ) < E)
    (hw : ∀ t : K, f.rootMultiplicity t = k → ∀ q v, w ≤ q →
      Value (center t P) (y K^q*center t Q) (r*k) N i v → v = 0) :
    Sparse P Q m N E F i := by
  refine sparse_group hb hn hcard hi ?_
  intro t he q v hq hv
  rcases hmass t with ha|ha
  · exact ratio_light (hs.centered t) ht hc hh (Nat.mul_pos hr he) (Nat.mul_le_mul_left r ha) hv
  rw [ha] at hv
  exact hw t ha _ _ (hq ha) hv

end J2.MomentOrder
