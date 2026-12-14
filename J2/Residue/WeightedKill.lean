module

public import J2.Residue.RationalSharp
public import J2.Residue.Unpad

/-! # Eliminating a rational moment in a tilted exterior chart -/

@[expose] public section
noncomputable section
namespace J2.Residue
open MvPolynomial

variable {K : Type*} [Field K] {P Q R B G S : Plane K}
    {E F H L γ i j k p m n a b u d l N : ℕ} {c : ℤ}

theorem level_pow (h : Level (dir b a) P m) (p : ℕ) :
    Level (dir b a) (P^p) (p*m) := by
  unfold Level
  rw [Nat.cast_mul,mul_assoc]
  exact h.pow p

theorem Table.tilt_product (h : Table P Q R m n γ) (hg : Level (dir 1 γ) G j)
    (ht : Level (dir b a) G j) (he : u+a = b*γ) :
    zoom u b (invert γ (j+n) (G*Q)) =
      x K^(u*j)*(reindex (dir b a) (j*(a:ℤ)) 1 G * zoom u b (invert γ n Q)) := by
  have hq : invert γ (j+n) (G*Q) = invert γ j G*invert γ n Q := by
    unfold Level at hg
    rw [dir_one] at hg
    unfold invert
    rw [Nat.cast_add,add_mul,hg.reindex_mul h.second]
  obtain ⟨hb,hb'⟩ := Residue.tilt hg ht he
  rw [hq,map_mul]
  rw [← Nat.cast_mul] at hb hb'
  rw [zoom_eq hb,hb',mul_assoc]

theorem Table.tilt_power (h : Table P Q R m n γ) (t : Table (P^p) (G*Q) S (p*m) (j+n) γ)
    (hG : Level (dir 1 γ) G j) (hg : Level (dir b a) G j) (hp : Level (dir b a) P m)
    (hb : 0 < b) (he : u+a = b*γ) (hr : entry S i (p*m-1) ≠ 0)
    (hd : i+d+(p*m-1)*γ = (j+n)*γ) (hl : l+u*j = b*d+u*(p*m-1)) (N : ℕ) :
    let A := reindex (dir b a) (m*(a:ℤ)) 1 P
    let W := reindex (dir b a) (j*(a:ℤ)) 1 G
    ∃ T, Piece (A^p) (W*zoom u b (invert γ n Q)) (A^p) T (p*m) N ∧ entry T l (p*m-1) ≠ 0 := by
  have hw := t.tilt (level_pow hp p) he (u*j+N)
  unfold Level at hp
  rw [dir_one] at hp
  rw [h.tilt_product hG hg he,Nat.cast_mul,mul_assoc,hp.reindex_pow] at hw
  obtain ⟨T,hT,hT'⟩ := hw.unpad
  refine ⟨T,hT,?_⟩
  rw [← entry_pad T l (p*m-1) (u*j),← hT',hl,entry_zoom u hb,t.reverse_entry hd]
  exact hr

theorem Table.weighted_kill [CharZero K] [IsAlgClosed K]
    (h : Table P Q R m n γ) (t : Table (P^p) (G*Q) S (p*m) (j+n) γ)
    (hs : Source P Q E F c) (hc : c ≤ (E:ℤ)+F)
    (hE : E+L = m*γ) (hF : F+H = n*γ) (hc' : (γ:ℤ)-c ≤ L)
    (hG : Level (dir 1 γ) G j) (hg : Level (dir b a) G j) (hp : Level (dir b a) P m)
    (hb : 0 < b) (he : u+a = b*γ) (hp' : 0 < p) (hm : 0 < m)
    (hd : i+d+(p*m-1)*γ = (j+n)*γ) (hl : l+u*j = b*d+u*(p*m-1))
    (hc₀ : (b:ℤ)*(γ-c)-u ≤ 0) (hk : u*m ≤ b*L) (h₀ : b*L-u*m = k)
    (ht : p*k+l < b*H ∨ (p*k+l ≤ b*H+1 ∧
      ∀ z : K, (faceCol (dir b a) (m*(a:ℤ)) P).rootMultiplicity z ≤ k ∧
        ((faceCol (dir b a) (m*(a:ℤ)) P).rootMultiplicity z = k →
          (faceCol (dir b a) (j*(a:ℤ)) G).eval z = 0))) :
    entry S i (p*m-1) = 0 := by
  by_contra hn
  obtain ⟨T,hT,hT'⟩ := h.tilt_power t hG hg hp hb he hn hd hl (l+2*(p*k)+1)
  obtain ⟨hw,hw'⟩ := Residue.tilt h.first hp he
  have hj := (h.source hs hc hE hF).change hc' hk hw
  rw [hw',h₀] at hj
  have hv := hj.single.denominator hp'
  have hpos := Nat.mul_pos hp' hm
  rcases ht with ht|⟨ht,hr⟩
  · have hx := hT.rational_global hpos (Nat.lt_succ_self _) hT' (hv.multiply _)
      ((mul_nonpos_of_nonpos_of_nonneg hc₀ (Int.natCast_nonneg _)).trans (Int.natCast_nonneg _))
    exact (mul_neg_of_neg_of_pos (by omega : (↑(p*k:ℕ):ℤ)+l-↑(b*H:ℕ) < 0)
      (Int.natCast_pos.mpr hpos)).not_ge ((Int.natCast_nonneg _).trans hx)
  apply hT' (hT.kill_factor hpos (Nat.lt_succ_self _) hv hc₀ ht _)
  intro z
  unfold Level at hp hg
  rw [dir_one] at hp hg
  rw [map_pow,hp.border_reindex,hg.border_reindex]
  have hx : faceCol (dir b a) (m*(a:ℤ)) P ≠ 0 :=
    (top_of_mem hp (by
      apply mem_support_iff.mpr
      rw [← border_coeff,h.monic.border_top]
      exact one_ne_zero) (by simp [wt_idx])).faceCol_ne (by simp [hb.ne'])
  unfold faceCol col at hx
  rw [order_pow hx]
  exact ⟨Nat.mul_le_mul_left p (hr z).1,fun heq =>
    (hr z).2 (Nat.eq_of_mul_eq_mul_left hp' heq)⟩

end J2.Residue
