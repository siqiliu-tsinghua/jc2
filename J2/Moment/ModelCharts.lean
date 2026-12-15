module

public import J2.Moment.Prepare
public import J2.Residue.Unpad
public import J2.Moment.Proper
public import J2.Moment.Unit
public import J2.Residue.RationalSharp

/-! # Finite monic normalization at several exceptional roots -/

@[expose] public section
noncomputable section
namespace J2.Moment
open MvPolynomial Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H Z : Plane K} {N m e f u v r : ℕ} {c : ℤ}

theorem Prepared.rational_charts {B : Plane K} {W V : Plane K} {t : ℕ} (h : Prepared P B W V m t)
    (ht : N+2*e+u*m+r ≤ t) (hm : 0 < m)
    (hu : 0 < u) (hv : 0 < v) (hs : RationalSource P Q e f c)
    (hc : ∀ z : K, ∀ k : ℕ, 0 < k → (border P).rootMultiplicity z = k →
      (Bound (inward u v) (center z P) (-((u:ℤ)*k)) ∧
        Bound (inward u v) (center z Q) (-(r:ℤ)) ∧ ∀ i < N, v*i+u*(k-1) < r) ∨
      (c*k ≤ e ∧ ∀ i < N, ((e:ℤ)+i-f)*k < e)) :
    Quiet B (W*Q) m N := by
  intro L T hr i hi
  rw [mul_left_comm L] at hr ⊢
  have h := h.piece hr
  by_contra he
  obtain ⟨z,k,U,W,hk,hl,hz,hw,ht,hw'⟩ := h.pole hm (by omega : i < t) he
  rcases hc z k hk hz with ⟨h₁,h₂,h₃⟩ | ⟨h₁,h₂⟩
  · have hx := hw.zoom hk ht hu hv h₁ (show u*k+r ≤ v*t by
      have := Nat.mul_le_mul_left u hl
      exact le_trans (by omega) (Nat.le_mul_of_pos_left t hv))
    have hd : x K^r ∣ zoom u v (center z (L*Q)) := by
      rw [map_mul,map_mul,zoom_eq h₂]
      exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    have ht' := hx.cancel (h₃ i hi) ((pow_dvd_pow _ (h₃ i hi)).trans hd)
    rw [entry_zoom u hv] at ht'
    exact hw' ht'
  exact not_le_of_gt (h₂ i hi) (hw.rational_weight hk ht (by omega) hw'
    ((hs.multiply L).centered z) h₁)

theorem Prepared.charts {B : Plane K} {W V : Plane K} {t : ℕ} (h : Prepared P B W V m t)
    (ht : N+2*e+u*m+r ≤ t) (hm : 0 < m)
    (hu : 0 < u) (hv : 0 < v) (hs : PowerSource P Q e f c)
    (hc : ∀ z : K, ∀ k : ℕ, 0 < k → (border P).rootMultiplicity z = k →
      (Bound (inward u v) (center z P) (-((u:ℤ)*k)) ∧
        Bound (inward u v) (center z Q) (-(r:ℤ)) ∧ ∀ i < N, v*i+u*(k-1) < r) ∨
      (c*k ≤ e ∧ ∀ i < N, ((e:ℤ)+i-f)*k < e)) :
    Quiet B (W*Q) m N := by
  apply h.rational_charts ht hm hu hv _ hc
  simpa only [pow_one,one_mul] using hs.denominator (by decide : 0 < 1)

omit [CharZero K] [IsAlgClosed K] in
theorem Prepared.proper_piece {B : Plane K} {A D : Plane K} {t k i : ℕ}
    (h : Prepared P B A D m t) (hm : 0 < m) (hh : MonicY H (k+1))
    (hq : Quiet B (A*(H*Q)) m N) (hz : x K^N ∣ H*Q-P*Z)
    (hi : i < N) (ht : N ≤ t) :
    ∃ (U : Polynomial K) (L S : Plane K), Piece P Q B S m t ∧ U.natDegree ≤ k ∧
      U.coeff k = entry S i (m-1) ∧
      U = coeffX (Z-H*L) i := by
  obtain ⟨T,hT⟩ := h.repr
  obtain ⟨V,hV⟩ := h.unit
  obtain ⟨U,hU⟩ := hz
  have hh' : x K^N ∣ H*(A*Q)-B*Z := by
    refine ⟨A*U+x K^(t-N)*(A*T*Z-V*B*Z),?_⟩
    rw [mul_add,← mul_assoc (x K^N) (x K^(t-N)),← pow_add,Nat.add_sub_of_le ht]
    linear_combination A*hU + A*Z*hT - B*Z*hV
  obtain ⟨d,hd⟩ := bound_exists (A*Q) (axis 1)
  obtain ⟨L,_,hL⟩ := h.monic.divide hm hd
  rw [mul_left_comm] at hq
  obtain ⟨A,ha,hb,hc⟩ := Moment.proper h.monic hm hh hq hh' hL (L := L) (by ring) hi
  exact ⟨A,L,_,h.piece hL,ha,hb,hc⟩

omit [CharZero K] [IsAlgClosed K] in
theorem Prepared.proper_at {B U V : Plane K} {w : K} {t k i : ℕ}
    (h : Prepared P B U V m t) (hm : 0 < m) (hh : MonicY H (k+1))
    (hq : Quiet B (U*(H*Q)) m N) (hz : x K^N ∣ H*Q-P*Z)
    (hv : AtIndex P Q m t i w) (hi : i < N) (ht : N ≤ t) :
    ∃ (A : Polynomial K) (L : Plane K), A.natDegree ≤ k ∧ A.coeff k = w ∧
      A = coeffX (Z-H*L) i := by
  obtain ⟨A,L,R,hr,ha,hb,hc⟩ := h.proper_piece hm hh hq hz hi ht
  obtain ⟨D,S,hS,rfl⟩ := hv
  have hD := hS.border_of_degree (by omega) h.monic.border_monic h.monic.border_degree
    (one_ne_zero : (1:K) ≠ 0) (by rw [h.fiber,map_one,one_mul])
  have he := x_dvd_entry (hr.unique hS hD.symm) (hi.trans_le ht) (m-1)
  rw [entry_sub,sub_eq_zero] at he
  exact ⟨A,L,ha,hb.trans he,hc⟩

omit [CharZero K] [IsAlgClosed K] in
theorem Model.prepared {B : Plane K} {w : Polynomial K} {t : ℕ} (h : Model P B w m t)
    (ht : 0 < t) : Prepared P B (along w) (along (slice P m)) m t :=
  ⟨h.monic,h.border_eq ht,by rw [border_along,h.at_zero,map_one],h.unit,h.repr⟩

theorem Model.rational_charts {B : Plane K} {w : Polynomial K} {t : ℕ} (h : Model P B w m t)
    (ht : N+2*e+u*m+r ≤ t) (hm : 0 < m)
    (hu : 0 < u) (hv : 0 < v) (hs : RationalSource P Q e f c)
    (hc : ∀ z : K, ∀ k : ℕ, 0 < k → (border P).rootMultiplicity z = k →
      (Bound (inward u v) (center z P) (-((u:ℤ)*k)) ∧
        Bound (inward u v) (center z Q) (-(r:ℤ)) ∧ ∀ i < N, v*i+u*(k-1) < r) ∨
      (c*k ≤ e ∧ ∀ i < N, ((e:ℤ)+i-f)*k < e)) :
    Quiet B (along w*Q) m N := by
  exact (h.prepared (lt_of_lt_of_le (by have := Nat.mul_pos hu hm; omega) ht)).rational_charts
    ht hm hu hv hs hc

theorem Model.charts {B : Plane K} {w : Polynomial K} {t : ℕ} (h : Model P B w m t)
    (ht : N+2*e+u*m+r ≤ t) (hm : 0 < m)
    (hu : 0 < u) (hv : 0 < v) (hs : PowerSource P Q e f c)
    (hc : ∀ z : K, ∀ k : ℕ, 0 < k → (border P).rootMultiplicity z = k →
      (Bound (inward u v) (center z P) (-((u:ℤ)*k)) ∧
        Bound (inward u v) (center z Q) (-(r:ℤ)) ∧ ∀ i < N, v*i+u*(k-1) < r) ∨
      (c*k ≤ e ∧ ∀ i < N, ((e:ℤ)+i-f)*k < e)) :
    Quiet B (along w*Q) m N := by
  apply h.rational_charts ht hm hu hv _ hc
  simpa only [pow_one,one_mul] using hs.denominator (by decide : 0 < 1)

omit [CharZero K] [IsAlgClosed K] in
theorem Model.proper_piece {B : Plane K} {a : Polynomial K} {t k i : ℕ}
    (h : Model P B a m t) (hm : 0 < m) (hh : MonicY H (k+1))
    (hq : Quiet B (along a*(H*Q)) m N) (hz : x K^N ∣ H*Q-P*Z)
    (hi : i < N) (ht : N ≤ t) :
    ∃ (U : Polynomial K) (L S : Plane K), Piece P Q B S m t ∧ U.natDegree ≤ k ∧
      U.coeff k = entry S i (m-1) ∧
      U = coeffX (Z-H*L) i := by
  exact (h.prepared (by omega)).proper_piece hm hh hq hz hi ht

omit [CharZero K] [IsAlgClosed K] in
theorem Model.proper {B : Plane K} {a W : Polynomial K} {t k i : ℕ}
    (h : Model P B a m t) (hm : 0 < m) (hh : MonicY H (k+1))
    (hq : Quiet B (along a*(H*Q)) m N) (hz : x K^N ∣ H*Q-P*Z)
    (hp : Poly P Q m W) (hi : i < N) (ht : N ≤ t) :
    ∃ (U : Polynomial K) (L : Plane K), U.natDegree ≤ k ∧ U.coeff k = W.coeff i ∧
      U = coeffX (Z-H*L) i := by
  obtain ⟨A,L,R,hr,ha,hb,hc⟩ := h.proper_piece hm hh hq hz hi ht
  obtain ⟨D,S,hS,hD,he⟩ := hp.jet hm (show 0 < t by omega)
  have hj := hr.unique hS ((h.border_eq (by omega)).trans hD.symm)
  have h₁ := x_dvd_entry hj (hi.trans_le ht) (m-1)
  rw [entry_sub,sub_eq_zero] at h₁
  exact ⟨A,L,ha,hb.trans (h₁.trans (he _ (hi.trans_le ht))),hc⟩

end J2.Moment
