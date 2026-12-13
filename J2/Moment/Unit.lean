module

public import J2.Moment.Residue
public import J2.Residue.Polynomial
public import J2.Residue.Mirror

/-! # Finite monic normalization for a column with invertible leading term

The leading coefficient only needs to have value one at the base point.
After clearing it to a finite precision, the monic remainder still
represents the original residue at that precision.
-/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.Moment
open Residue

variable {K : Type*} [Field K] {P Q B R L Z : Plane K} {m N i j k l : ℕ} {d : ℤ}
    {u W : Polynomial K}

structure Model (P B : Plane K) (u : Polynomial K) (m N : ℕ) : Prop where
  monic : MonicY B m
  at_zero : (slice P m).eval 0 = 1
  unit : x K^N ∣ 1 - along u*along (slice P m)
  repr : x K^N ∣ P-B*along (slice P m)

theorem model (hp : Bound (axis 1) P m) (ht : (slice P m).eval 0 = 1) (N : ℕ) :
    ∃ B u, Model P B u m N := by
  let a := slice P m
  obtain ⟨u,v,hu⟩ := invert_unit (ht.trans_ne one_ne_zero) N
  have hu' : 1-along u*along a = x K^N*along v := by
    rw [← map_mul,← map_one along,← map_sub,hu,map_mul,map_pow,along_X]
  let B := along u*P+along (1-u*a)*y K^m
  have hb : MonicY B m := by
    refine ⟨(((along_bound u).mul hp).mono (by omega)).add (along_term_bound _ _),?_⟩
    dsimp only [B]
    rw [slice_add,slice_along_mul,slice_along_term,ite_eq_left rfl]
    unfold a
    ring
  refine ⟨B,u,hb,ht,⟨_,hu'⟩,along v*(P-along a*y K^m),?_⟩
  change P-B*along a = _
  dsimp only [B]
  rw [map_sub,map_one,map_mul]
  linear_combination (P-along a*y K^m)*hu'

namespace Model
variable (h : Model P B u m N)
include h

theorem border_eq (hn : 0 < N) : border B = border P := by
  obtain ⟨T,hT⟩ := h.repr
  have he := (border_of_pad (sub_eq_iff_eq_add'.mp hT) hn).symm
  simpa only [map_mul,border_along,h.at_zero,map_one,mul_one] using he

theorem piece (hl : Low (along u*Q-B*L) m) :
    Piece P Q B (along u*Q-B*L) m N := by
  obtain ⟨T,hT⟩ := h.repr
  obtain ⟨V,hV⟩ := h.unit
  refine ⟨h.monic,hl,along (slice P m),L*along (slice P m),T,V*Q,?_,
    sub_eq_iff_eq_add'.mp hT,?_⟩
  · rw [border_along,h.at_zero,map_one]
    exact ⟨0,1,by simp⟩
  linear_combination Q*hV

theorem quiet [CharZero K] [IsAlgClosed K] {e f a b r : ℕ} {c : ℤ}
    (hm : 0 < m) (hh : (border P).rootMultiplicity 0 = k)
    (ha : 0 < a) (hb : 0 < b)
    (hw : Bound (inward a b) P (-((a:ℤ)*k))) (hq : Bound (inward a b) Q (-(r:ℤ)))
    (hs : PowerSource P Q e f c)
    (hl : ∀ i < l, ∀ z : K, z ≠ 0 → 0 < (border P).rootMultiplicity z →
      c*(border P).rootMultiplicity z ≤ e ∧
        ((e:ℤ)+i-f)*(border P).rootMultiplicity z < e)
    (ht : ∀ i < l, b*i+a*(k-1) < r) (hn : l+2*e+a*k+r ≤ N) :
    Quiet B (along u*Q) m l := by
  intro L T hr i hi
  rw [mul_left_comm L] at hr ⊢
  exact piece_zero hm hh ha hb hw hq hs hl ht (h.piece hr) hi (by omega)

theorem clear (hm : 0 < m) (hl : l ≤ N) (hq : Bound (axis 1) Q d)
    (hs : Quiet B (along u*Q) m l) :
    ∃ Z : Plane K, Bound (axis 1) Z (d-m) ∧ Bound (axis 0) Z ((l:ℤ)-1) ∧
      x K^l ∣ Q-P*Z := by
  obtain ⟨T,ht⟩ := h.repr
  obtain ⟨V,hV⟩ := h.unit
  obtain ⟨U,hu,hw,S,hS⟩ := hs.clear h.monic hm (((along_bound _).mul hq).mono (by omega : 0+d ≤ d))
  refine ⟨U,hu,hw,S*along (slice P m)+x K^(N-l)*(V*Q-T*U),?_⟩
  rw [mul_add,← mul_assoc (x K^l) (x K^(N-l)),← pow_add,Nat.add_sub_of_le hl]
  linear_combination along (slice P m)*hS + Q*hV - U*ht

theorem compare (hp : Poly P Q m W) (hm : 0 < m) (hl : l ≤ N)
    (hs : Quiet B (along u*(y K^(k+1)*Q)) m l)
    (hz : x K^l ∣ y K^(k+1)*Q-P*Z) (hi : i < l) : entry Z i k = W.coeff i := by
  obtain ⟨T,ht⟩ := h.repr
  obtain ⟨V,hV⟩ := h.unit
  obtain ⟨U,hU⟩ := hz
  have hh : x K^l ∣ y K^(k+1)*(along u*Q)-B*Z := by
    refine ⟨along u*U+x K^(N-l)*(along u*T*Z-V*B*Z),?_⟩
    rw [mul_add,← mul_assoc (x K^l) (x K^(N-l)),← pow_add,Nat.add_sub_of_le hl]
    linear_combination along u*hU + along u*Z*ht - B*Z*hV
  obtain ⟨d,hd⟩ := bound_exists (along u*Q) (axis 1)
  obtain ⟨L,_,hL⟩ := h.monic.divide hm hd
  have hn := hi.trans_le hl
  obtain ⟨D,S,hS,hD,he⟩ := hp.jet hm (show 0 < N by omega)
  have hj := (h.piece hL).unique hS ((h.border_eq (by omega)).trans hD.symm)
  rw [mul_left_comm] at hs
  have hv := Moment.compare h.monic hm hs hh hL (L := L) (by ring) hi
  have ht := x_dvd_entry hj hn (m-1)
  rw [entry_sub,sub_eq_zero] at ht
  exact hv.trans (ht.trans (he _ hn))

end Model

end J2.Moment
