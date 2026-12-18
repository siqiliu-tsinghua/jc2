module

public import J2.Residue.SingleSeries
public import J2.Path.SideExpansion
public import J2.Cover.Full
public import J2.Residue.Two

/-! # Horizontal residue vanishing through a ramified intermediate side -/

@[expose] public section
noncomputable section
namespace J2.Residue
open Polynomial

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q H T L : Plane K} {z : K} {r s m b M B g w u v D E c C l k d i j N e a : ℕ}

/-- Carry a zero of the horizontal residue across an intermediate side.
The bounds on its nonzero roots isolate the entire contribution at zero. -/
theorem side_series_bounded {l' : ℕ} (h : Branch P Q H z g r s M B w 1 D c k)
    (t : PositiveSide P Q L r s g m b M B u v l E C)
    (hh : Horizontal P Q T r s m b)
    (hs : ∀ x : K, x ≠ 0 → (row T).rootMultiplicity x ≤ b)
    (ha : 0 < a) (ht : a*b ≤ m ∨ (a-1)*b < m ∧ 1 < a)
    (hd : 0 < d) (hu : u = v*w+d) (he : E = v*D+d*B)
    (hslope : s*E+u = r*E+e) (hi : e < v*a+i)
    (hj : v*j+d*(s*B) = i+d*(r*B-1)) (hn : j < N)
    (hb : 0 < r*B) (hb' : r*B < r*b)
    (hmass : ∀ x : K, x ≠ 0 → (col L).rootMultiplicity x ≤ l')
    (hl : ∀ y : ℕ, y ≤ r*l' → (C:ℤ)*y ≤ ↑(r*E:ℕ) ∧ ((↑(r*E:ℕ):ℤ)+i-↑(s*E:ℕ))*y < ↑(r*E:ℕ)) :
    ∃ (U V B' W : Plane K) (J : K),
      Poles.Face r s D c B U V (GD.unitLeading (col H)) J ∧
      Piece U V B' W (r*B) N ∧ border B' = border U ∧ entry W j (r*B-1) = 0 := by
  obtain ⟨α,β,J,hα,hβ,hf⟩ := Cover.face_coordinates h
  have hP := h.minimal.horizontal hh.left
  have hQ := h.minimal.horizontal_right hh.right
  obtain ⟨n,R,hr⟩ := fraction hP.bound (hb.trans hb') hQ.bound
  have hm := pow_ne_zero n hh.top_orders.1
  obtain ⟨_,hk⟩ := only_denominator hh hs hr hm
  let big := i+2*(r*E)+1+(d*(r*B)+(d*(s*B)+v*N))
  obtain ⟨S,W,hw,h0,ho,hsrc,hx⟩ := t.expansion_bounded hP hr hα hβ hslope
    (N := big) (by unfold big; omega) hmass
  have hz := hw.select_zero h0 hb hb' (i := i) (by unfold big; omega) hsrc
    (fun y hy _ => hl _ (ho y hy))
  have hw₀ : entry W i (r*b-1) = 0 := by
    rw [← slice_coeff]
    apply hx.vanish (mul_ne_zero hm hh.top_orders.1) hk t.vp' (by unfold big; omega) _ hi
    intro hne
    rcases ht with ht|⟨ht,h₁⟩
    · exact hh.infinity hr hm hne ha ht
    have := hh.ceiling hr hm hne (by omega : 0 < a-1) ht
    omega
  rw [hw₀] at hz
  obtain ⟨h₁,h₂⟩ := t.first.bound.ramified_gap (w := w) (d := d) (m := r*B)
    h.leading_left.bound (by rw [he]; ring) hu
  obtain ⟨h₃,h₄⟩ := t.second.bound.ramified_gap (w := w) (d := d) (m := s*B)
    h.leading_right.bound (by rw [he]; ring) hu
  have h₅ := hz.next hb hd (by decide : 0 < 1) (h₁.C_mul α) (h₃.C_mul β)
    (j := v*j) (M := v*N) (by simpa using hj) (by unfold big; rw [one_mul]; omega)
  simp only [Nat.cast_one] at hf h₅
  rw [reindex_C_mul,reindex_C_mul,h₂,h₄,← ramify_C v α,← ramify_C v β,← map_mul,← map_mul] at h₅
  obtain ⟨B',W',hp,hl',hz'⟩ := h₅.unramify t.vp' hb hn
    (by rw [hf.first]; exact hf.monic.pow _) (by rw [hf.first,natDegree_pow,hf.degree])
  exact ⟨_,_,_,_,_,hf,hp,hl',hz'⟩

theorem side_series (h : Branch P Q H z g r s M B w 1 D c k)
    (t : PositiveSide P Q L r s g m b M B u v l E C)
    (hh : Horizontal P Q T r s m b)
    (hs : ∀ x : K, x ≠ 0 → (row T).rootMultiplicity x ≤ b)
    (ha : 0 < a) (ht : a*b ≤ m ∨ (a-1)*b < m ∧ 1 < a)
    (hd : 0 < d) (hu : u = v*w+d) (he : E = v*D+d*B)
    (hslope : s*E+u = r*E+e) (hi : e < v*a+i)
    (hj : v*j+d*(s*B) = i+d*(r*B-1)) (hn : j < N)
    (hb : 0 < r*B) (hb' : r*B < r*b)
    (hl : ∀ y : ℕ, y ≤ r*l → (C:ℤ)*y ≤ ↑(r*E:ℕ) ∧ ((↑(r*E:ℕ):ℤ)+i-↑(s*E:ℕ))*y < ↑(r*E:ℕ)) :
    ∃ (U V B' W : Plane K) (J : K),
      Poles.Face r s D c B U V (GD.unitLeading (col H)) J ∧
      Piece U V B' W (r*B) N ∧ border B' = border U ∧ entry W j (r*B-1) = 0 :=
  side_series_bounded h t hh hs ha ht hd hu he hslope hi hj hn hb hb'
    (fun _ => t.col_order_le) hl

end J2.Residue
