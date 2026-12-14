module

public import J2.Moment.Residue
public import J2.Residue.Prepare
public import J2.Residue.Two

/-! # Clearing and reading finite quotients with a drop of vertical degree -/

@[expose] public section
noncomputable section
namespace J2.Moment
open MvPolynomial Residue

variable {K : Type*} [Field K] {P Q B R L Z U V W : Plane K} {m N i j k l : ℕ}

/-- The unit factor may depend on the vertical variable. -/
structure Prepared (P B U V : Plane K) (m N : ℕ) : Prop where
  monic : MonicY B m
  fiber : border B = border P
  constant : border V = 1
  unit : x K^N ∣ 1-U*V
  repr : x K^N ∣ P-B*V

theorem preparation (hp : (border P).Monic) (hd : (border P).natDegree = m)
    (hm : 0 < m) (hn : 0 < N) : ∃ B U V, Prepared P B U V m N := by
  obtain ⟨B,V,Z,hb,he,hv,hz⟩ := Residue.prepare hp hd hm hn
  obtain ⟨L,hl⟩ := x_dvd (P := 1-V) (by simp [hv])
  have hi (n : ℕ) : ∃ U, x K^n ∣ 1-U*V := by
    induction n with
    | zero => exact ⟨0,by simp⟩
    | succ n ih =>
      obtain ⟨U,T,hT⟩ := ih
      refine ⟨U+x K^n*T,T*L,?_⟩
      rw [pow_succ]
      linear_combination hT+x K^n*T*hl
  obtain ⟨U,hu⟩ := hi N
  exact ⟨B,U,V,hb,he,hv,hu,Z,by rw [hz]; ring⟩

namespace Prepared
variable (h : Prepared P B U V m N)
include h

theorem piece (hl : Low (U*Q-B*L) m) :
    Piece P Q B (U*Q-B*L) m N := by
  obtain ⟨T,hT⟩ := h.repr
  obtain ⟨D,hD⟩ := h.unit
  refine ⟨h.monic,hl,V,L*V,T,D*Q,by rw [h.constant]; exact ⟨0,1,by simp⟩,
    sub_eq_iff_eq_add'.mp hT,?_⟩
  linear_combination Q*hD

theorem quiet [CharZero K] [IsAlgClosed K] {e f a b r : ℕ} {c : ℤ}
    (hm : 0 < m) (hh : (border P).rootMultiplicity 0 = k)
    (ha : 0 < a) (hb : 0 < b)
    (hw : Bound (inward a b) P (-((a:ℤ)*k))) (hq : Bound (inward a b) Q (-(r:ℤ)))
    (hs : PowerSource P Q e f c)
    (hl : ∀ i < l, ∀ z : K, z ≠ 0 → 0 < (border P).rootMultiplicity z →
      c*(border P).rootMultiplicity z ≤ e ∧
        ((e:ℤ)+i-f)*(border P).rootMultiplicity z < e)
    (ht : ∀ i < l, b*i+a*(k-1) < r) (hn : l+2*e+a*k+r ≤ N) :
    Quiet B (U*Q) m l := by
  intro L T hr i hi
  rw [mul_left_comm L] at hr ⊢
  exact piece_zero hm hh ha hb hw hq hs hl ht (h.piece hr) hi (by omega)

theorem clear (hm : 0 < m) (hl : l ≤ N) (hs : Quiet B (U*Q) m l) :
    ∃ Z : Plane K, Bound (axis 0) Z ((l:ℤ)-1) ∧ x K^l ∣ Q-P*Z := by
  obtain ⟨T,ht⟩ := h.repr
  obtain ⟨D,hD⟩ := h.unit
  obtain ⟨_,hd⟩ := bound_exists (U*Q) (axis 1)
  obtain ⟨Z,_,hw,S,hS⟩ := hs.clear h.monic hm hd
  refine ⟨Z,hw,S*V+x K^(N-l)*(D*Q-T*Z),?_⟩
  rw [mul_add,← mul_assoc (x K^l) (x K^(N-l)),← pow_add,Nat.add_sub_of_le hl]
  linear_combination V*hS + Q*hD - Z*ht

omit h in
theorem compare {D : Plane K} (h : Prepared P B W D m N) {v : K}
    (hm : 0 < m) (hl : l ≤ N) (hs : Quiet B (W*(y K^(k+1)*Q)) m l)
    (hz : x K^l ∣ y K^(k+1)*Q-P*Z) (hi : i < l)
    (hv : AtIndex P Q m N i v) : entry Z i k = v := by
  obtain ⟨T,ht⟩ := h.repr
  obtain ⟨V,hV⟩ := h.unit
  obtain ⟨U,hU⟩ := hz
  have hh : x K^l ∣ y K^(k+1)*(W*Q)-B*Z := by
    refine ⟨W*U+x K^(N-l)*(W*T*Z-V*B*Z),?_⟩
    rw [mul_add,← mul_assoc (x K^l) (x K^(N-l)),← pow_add,Nat.add_sub_of_le hl]
    linear_combination W*hU + W*Z*ht - B*Z*hV
  obtain ⟨d,hd⟩ := bound_exists (W*Q) (axis 1)
  obtain ⟨L,_,hL⟩ := h.monic.divide hm hd
  have hn := hi.trans_le hl
  obtain ⟨B',S,hS,rfl⟩ := hv
  have hb := hS.border_of_degree (by omega) (h.fiber ▸ h.monic.border_monic : (border P).Monic)
    (h.fiber ▸ h.monic.border_degree) (one_ne_zero (α := K)) (by simp)
  have hj := (h.piece hL).unique hS (h.fiber.trans hb.symm)
  rw [mul_left_comm] at hs
  have hq := Moment.compare h.monic hm hs hh hL (L := L) (by ring) hi
  have ht := x_dvd_entry hj hn (m-1)
  rw [entry_sub,sub_eq_zero] at ht
  exact hq.trans ht

end Prepared

end J2.Moment
