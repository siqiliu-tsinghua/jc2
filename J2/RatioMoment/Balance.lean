module

public import J2.RatioMoment.Direction
public import J2.PairColumns.Only
public import J2.PowerTrace.Ratio

/-! # One distinguished crossing with light horizontal roots -/

@[expose] public section
noncomputable section
namespace J2.RatioMoment
open Polynomial Residue MomentOrder PairColumns

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q T R U V H : Plane K} {z : K} {F : K[X]}
    {r s g M A B u v D c k e N n p j i : ℕ}

omit [IsAlgClosed K] [CharZero K] in
/-- Passing to the face commutes with forming every power ratio in either orientation. -/
theorem powers_series {a b : K} (hp : Top (axis 1) P (↑(r*B:ℕ)))
    (h₁ : Bound (mixed u v) P (↑(r*D:ℕ))) (h₂ : Bound (mixed u v) Q (↑(s*D:ℕ)))
    (hv : 0 < v) (ha : a ≠ 0) (hb : b ≠ 0)
    (htop' : ∀ n, (slice ((MvPolynomial.C a*reindex (mixed u v) (↑(r*D:ℕ)) 1 P)^n)
      (n*(r*B))).eval 0 = 1) :
    ∀ {n p e : ℕ}, 0 < n*(r*B) → p*(s*D)+u = n*(r*D)+e →
      Series (P^n) (Q^p) ((MvPolynomial.C a*reindex (mixed u v) (↑(r*D:ℕ)) 1 P)^n)
        ((MvPolynomial.C b*reindex (mixed u v) (↑(s*D:ℕ)) 1 Q)^p) (n*(r*B)) u v e := by
  intro n p e hm he F R j N hN hr
  have hL : Bound (mixed u v) (P^n) (↑(n*(r*D):ℕ)) := by
    rw [Nat.cast_mul]
    exact h₁.pow n
  have hR : Bound (mixed u v) (Q^p) (↑(p*(s*D):ℕ)) := by
    rw [Nat.cast_mul]
    exact h₂.pow p
  have htop := hp.pow n
  rw [← Nat.cast_mul] at htop
  have ht : (slice (MvPolynomial.C (a^n)*reindex (mixed u v) (↑(n*(r*D):ℕ)) 1 (P^n))
      (n*(r*B))).eval 0 = 1 := by
    rw [Nat.cast_mul (α := ℤ) n,h₁.reindex_pow,map_pow,← mul_pow]
    exact htop' n
  have hy := (bound_y K (mixed u v)).pow j
  have hq : Bound (mixed u v) (y K^j*Q^p) (↑(j*u+p*(s*D):ℕ)) := by
    simpa only [Nat.cast_add,Nat.cast_mul,mixed_one] using hy.mul hR
  obtain ⟨T,W,hw,_,hx⟩ := hr.cover htop hm hv hL hq
    (pow_ne_zero n ha) (pow_ne_zero p hb)
    (e := e+u*j) (by rw [mul_comm j]; omega) hN (ht.trans_ne one_ne_zero)
  have hh : (↑(j*u+p*(s*D):ℕ):ℤ) = j*(mixed u v) 1+↑(p*(s*D):ℕ) := by simp
  rw [hh,hy.reindex_mul hR,reindex_ypow,mul_left_comm (MvPolynomial.C (b^p)),
    Nat.cast_mul (α := ℤ) n,h₁.reindex_pow,map_pow,← mul_pow,
    Nat.cast_mul (α := ℤ) p,h₂.reindex_pow,map_pow,← mul_pow] at hw
  exact ⟨T,W,hw,hx⟩

omit [IsAlgClosed K] in
/-- All positive denominator powers can share a single normalization of the face. -/
theorem common_series (h : Branch P Q H z g r s M B u v D c k)
    (hp : Top (axis 1) P (↑(r*B:ℕ))) :
    ∃ (U V : Plane K) (J : K), Poles.Face r s D c B U V (GD.unitLeading (col H)) J ∧
      ∀ {n p e : ℕ}, 0 < n*(r*B) → p*(s*D)+u = n*(r*D)+e →
        Series (P^n) (Q^p) (U^n) (V^p) (n*(r*B)) u v e := by
  obtain ⟨a,b,J,ha,hb,hf⟩ := Cover.face_coordinates h
  exact ⟨_,_,_,hf,powers_series hp h.leading_left.bound h.leading_right.bound h.edge.pos
    ha hb hf.power_top⟩

omit [IsAlgClosed K] in
theorem series (h : Branch P Q H z g r s M B u v D c k)
    (hp : Top (axis 1) P (↑(r*B:ℕ))) (hm : 0 < n*(r*B)) (he : p*(s*D)+u = n*(r*D)+e) :
    ∃ (U V : Plane K) (J : K), Poles.Face r s D c B U V (GD.unitLeading (col H)) J ∧
      Series (P^n) (Q^p) (U^n) (V^p) (n*(r*B)) u v e := by
  obtain ⟨U,V,J,hf,hs⟩ := common_series h hp
  exact ⟨U,V,J,hf,hs hm he⟩

omit [CharZero K] in
/-- A pole at the distinguished centre must pay its share of the total order
of decay. All other places may have poles up to their ordinary finite bound. -/
private theorem account {W D R : K[X]} {d : ℕ} (hW : W ≠ 0) (hD : D ≠ 0) (hR : R ≠ 0)
    (hd : R.natDegree*B+d*W.natDegree ≤ D.natDegree*B)
    (hc : D.rootMultiplicity 0*B < R.rootMultiplicity 0*B+d*W.rootMultiplicity 0)
    (hf : ∀ t : K, t ≠ 0 →
      D.rootMultiplicity t*B ≤ R.rootMultiplicity t*B+d*W.rootMultiplicity t) : False := by
  have hv := mul_ne_zero (pow_ne_zero B hD) (X_ne_zero (R := K))
  have hu := mul_ne_zero (pow_ne_zero B hR) (pow_ne_zero d hW)
  have ha : D^B*X ∣ R^B*W^d := by
    apply GD.dvd_of_orders hv
    intro t
    rw [rootMultiplicity_mul hv,rootMultiplicity_mul hu,order_pow hD,order_pow hR,order_pow hW]
    by_cases ht : t = 0
    · rw [ht,simple_order (f := (X:K[X])) (by simp) (by simp),mul_comm B,mul_comm B]
      exact hc
    rw [rootMultiplicity_eq_zero (by simpa [IsRoot] using ht : ¬ (X:K[X]).IsRoot t),
      add_zero,mul_comm B,mul_comm B]
    exact hf t ht
  have hn := natDegree_le_of_dvd ha hu
  rw [natDegree_mul (pow_ne_zero B hD) X_ne_zero,
    natDegree_mul (pow_ne_zero B hR) (pow_ne_zero d hW),natDegree_pow,natDegree_pow,natDegree_pow,
    natDegree_X,mul_comm B,mul_comm B] at hn
  omega

set_option maxHeartbeats 600000 in
theorem distributed {L S : Plane K} {l d : ℕ} (h : Horizontal L S T l d A B)
    (hK : Keller P Q) (hdeg : P.totalDegree = r*(A+B)) (hr : 0 < r)
    (h₁ : Bound (axis 1) P (↑(r*B:ℕ)))
    (orders : slice P (r*B) ≠ 0 ∧ (slice P (r*B)).natDegree = r*A ∧
      ∀ z : K, (slice P (r*B)).rootMultiplicity z = r*(row T).rootMultiplicity z)
    (ha : B ≤ A)
    (hs : ∀ t : K, t ≠ 0 → B < (row T).rootMultiplicity t →
      (row T).rootMultiplicity t = M ∧ ∃ U' V' : Plane K,
        Series (translateX t (P^n)) (translateX t (Q^p)) U' V' (n*(r*B)) u v e ∧
        ∀ {D W}, Piece U' (y K^j*V') D W (n*(r*B)) N → X^i ∣ slice W (n*(r*B)-1))
    (hM : (row T).rootMultiplicity 0 = M)
    (hp : 0 < p) (hn : 0 < n) (hz : Below (P^n) (Q^p) (n*(r*B)) j)
    (ht : Series (P^n) (Q^p) U V (n*(r*B)) u v e)
    (hv : 0 < v) (hi : i < N) (he : (e+u*j)*B < i*B+v*((j+1)*M))
    (hc : ∀ {D W}, Piece U (y K^j*V) D W (n*(r*B)) N → X^i ∣ slice W (n*(r*B)-1)) :
    NullResidue (P^n) (y K^j*Q^p) (n*(r*B)) := by
  obtain ⟨h₀,hd,ho⟩ := orders
  have hnr := Nat.mul_pos hn hr
  have hm := Nat.mul_pos hn (Nat.mul_pos hr h.pos)
  have h₂ := h₁.pow n
  rw [← Nat.cast_mul] at h₂
  have h₃ := h₁.slice_pow n
  have ht' := h₃.trans_ne (pow_ne_zero n h₀)
  have hd' : (slice (P^n) (n*(r*B))).natDegree = n*(r*A) := by rw [h₃,natDegree_pow,hd]
  obtain ⟨_,hq⟩ := bound_exists (y K^j*Q^p) (axis 1)
  obtain ⟨l,R,g⟩ := fraction h₂ hm hq
  have hA := pow_ne_zero l ht'
  have hD := mul_ne_zero hA ht'
  refine ⟨_,_,hA,g,?_⟩
  by_contra hR
  apply account (B := B) (d := j+1) h.ne hD hR
  · have hb := infinity g hp hn hz h₂ hm hA ht' hR hK (by
      rw [hd',Nat.cast_mul,Nat.cast_mul (α := ℤ) n (r*B),← mul_add]
      apply Bound.pow
      intro t hh
      have hx := degree_mem hh
      rw [degree_pair,hdeg,mul_add] at hx
      rw [wt_dir,mul_one,mul_one]
      omega) (by rw [hd']; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ha))
    rw [hd'] at hb
    rw [h.degree]
    apply Nat.le_of_mul_le_mul_left _ hnr
    convert hb using 1 <;> ring
  · have hb := cost ht.at_zero g hv hD hR hi hc
    rw [hM]
    apply Nat.lt_of_mul_lt_mul_left (a := v)
    have hh := Nat.mul_le_mul_right B hb
    rw [add_mul,add_mul,add_mul] at hh
    rw [mul_add,← mul_assoc v _ B,← mul_assoc v _ B]
    rw [add_mul] at he
    omega
  intro t ht₀
  obtain ⟨_,hw⟩ := h.clock
  have hh := hw.no_resonance t
  rw [one_mul] at hh
  by_cases hl : B < (row T).rootMultiplicity t
  · obtain ⟨hm',U',V',hs',hc'⟩ := hs t ht₀ hl
    have hb := cost hs' g hv hD hR hi hc'
    rw [hm']
    apply Nat.le_of_lt
    apply Nat.lt_of_mul_lt_mul_left (a := v)
    have hh' := Nat.mul_le_mul_right B hb
    rw [add_mul,add_mul,add_mul] at hh'
    rw [mul_add,← mul_assoc v _ B,← mul_assoc v _ B]
    rw [add_mul] at he
    omega
  have hx := finite g hp hn hz h₂ hK hD hR (z := t) (by
    rw [h₃,order_pow h₀,ho]
    exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left (by omega) hr) hn)
  rw [h₃,order_pow h₀,ho] at hx
  rw [h₃]
  apply Nat.le_of_mul_le_mul_left _ hnr
  convert hx using 1 <;> ring

theorem only_of_orders {L S : Plane K} {l d : ℕ} (h : Horizontal L S T l d A B)
    (hK : Keller P Q) (hdeg : P.totalDegree = r*(A+B)) (hr : 0 < r)
    (h₁ : Bound (axis 1) P (↑(r*B:ℕ)))
    (orders : slice P (r*B) ≠ 0 ∧ (slice P (r*B)).natDegree = r*A ∧
      ∀ z : K, (slice P (r*B)).rootMultiplicity z = r*(row T).rootMultiplicity z)
    (ha : B ≤ A)
    (hs : ∀ t : K, t ≠ 0 → (row T).rootMultiplicity t ≤ B)
    (hM : (row T).rootMultiplicity 0 = M)
    (hp : 0 < p) (hn : 0 < n) (hz : Below (P^n) (Q^p) (n*(r*B)) j)
    (ht : Series (P^n) (Q^p) U V (n*(r*B)) u v e)
    (hv : 0 < v) (hi : i < N) (he : (e+u*j)*B < i*B+v*((j+1)*M))
    (hc : ∀ {D W}, Piece U (y K^j*V) D W (n*(r*B)) N → X^i ∣ slice W (n*(r*B)-1)) :
    NullResidue (P^n) (y K^j*Q^p) (n*(r*B)) := by
  exact distributed h hK hdeg hr h₁ orders ha
    (fun t ht he => False.elim (he.not_ge (hs t ht))) hM hp hn hz ht hv hi he hc

theorem only (h : Horizontal P Q T r s A B) (ha : B ≤ A)
    (hs : ∀ t : K, t ≠ 0 → (row T).rootMultiplicity t ≤ B)
    (hM : (row T).rootMultiplicity 0 = M)
    (hp : 0 < p) (hn : 0 < n) (hz : Below (P^n) (Q^p) (n*(r*B)) j)
    (ht : Series (P^n) (Q^p) U V (n*(r*B)) u v e)
    (hv : 0 < v) (hi : i < N) (he : (e+u*j)*B < i*B+v*((j+1)*M))
    (hc : ∀ {D W}, Piece U (y K^j*V) D W (n*(r*B)) N → X^i ∣ slice W (n*(r*B)-1)) :
    NullResidue (P^n) (y K^j*Q^p) (n*(r*B)) := by
  exact only_of_orders h h.minimal.keller h.data.left h.data.left_pos
    (h.minimal.horizontal h.left).bound h.top_orders ha hs hM hp hn hz ht hv hi he hc

end J2.RatioMoment
