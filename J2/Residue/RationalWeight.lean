module

public import J2.Residue.Rational
public import J2.Poles.Gather

/-! # Pole inequality for powers in both numerator and denominator -/

@[expose] public section
noncomputable section
namespace J2.Residue

variable {K : Type*} [Field K] {P Q B R : Plane K} {k m N i E F : ℕ} {c : ℤ}

theorem Piece.rational_end [CharZero K] (h : Piece P Q B R k N) (hk : 0 < k)
    (hi : i < N) (hr : entry R i (k-1) ≠ 0) (hj : RationalSource P Q E F c)
    (hc : c*k ≤ E) (hh : ((E:ℤ)+i-F)*k < E) (he : E = 0) : False := by
  subst E
  have hc' := less_count hc hk
  rw [Nat.cast_one,mul_one,Nat.cast_zero] at hc'
  have hle : F ≤ i := by
    by_contra! hl
    exact hr (h.cancel hi (dvd_trans (pow_dvd_pow _ hl)
      (hj.regular hc' (h.degree hk (by omega)))))
  rw [Nat.cast_zero,zero_add] at hh
  exact not_le_of_gt hh (mul_nonneg (by omega) (Int.natCast_nonneg _))

set_option maxHeartbeats 600000 in
theorem Piece.rational_weight [CharZero K] [IsAlgClosed K] (h : Piece P Q B R k N)
    (hk : 0 < k) (he : border B = Polynomial.X^k) (hi : i+2*E < N)
    (hr : entry R i (k-1) ≠ 0) (hj : RationalSource P Q E F c) (hc : c*k ≤ E) :
    (E:ℤ) ≤ ((E:ℤ)+i-F)*k := by
  by_contra! hh
  induction k using Nat.strong_induction_on generalizing P Q B R N i E F c with
  | h k ik =>
    induction E using Nat.strong_induction_on generalizing P Q B R N i F c with
    | h E id =>
      have hE := Nat.pos_of_ne_zero (h.rational_end hk (by omega : i < N) hr hj hc hh)
      have hs := h.starts hk he (by omega)
      obtain ⟨a,b,ha,hb,hle,hw,ht⟩ := slope hs hk hE
      have hN := shift_precision hi hb hle
      have hi' : b*i+a*(k-1) < b*N-a*k := by omega
      have h₁ := Nat.mul_lt_mul_of_pos_left (by omega : E < N) hb
      have h' := h.zoom hk he ha hb hw (show a*k+(b*N-a*k) ≤ b*N by omega)
      have hr' : entry (Residue.zoom a b R) (b*i+a*(k-1)) (k-1) ≠ 0 := by rw [entry_zoom a hb]; exact hr
      have hj' := hj.change hs hk hc hle hw
      have hc' := shift_excess hc hle
      have hh' := shift_weight hh hk hb hle
      have hneq := h'.rational_end hk hi' hr' hj' hc' hh'
      obtain ⟨z,l,U,W,hl,hk',hz,h'',he',hr''⟩ := h'.pole hk hi' hr'
      have hjs := hj'.centered z
      have hcs := less_count hc' hk'
      have hhs := shrink_weight hh' hl hk'
      rcases hk'.eq_or_lt with hkl|hlt
      · cases hkl
        obtain ⟨hcop,hwide⟩ := ht (lt_of_not_ge fun hge => hneq (Nat.sub_eq_zero_of_le hge))
        have heq := integer_of_full hs hk ha hb hcop hwide hw hz
        have he'lt : b*E-a*k < E := by rw [heq,one_mul]; have := Nat.mul_pos ha hk; omega
        exact id _ he'lt h'' he' hN hr'' hjs hcs hhs
      · exact ik _ hlt h'' hl he' hN hr'' hjs hcs hhs

theorem Piece.rational_global [CharZero K] [IsAlgClosed K] (h : Piece P Q B R m N)
    (hm : 0 < m) (hi : i+2*E < N) (hr : entry R i (m-1) ≠ 0)
    (hj : RationalSource P Q E F c) (hc : c*m ≤ E) :
    (E:ℤ) ≤ ((E:ℤ)+i-F)*m := by
  obtain ⟨z,k,U,W,hk,hle,_,ht,he,hn⟩ := h.pole hm (by omega : i < N) hr
  by_contra! hh
  exact not_le_of_gt (shrink_weight hh hk hle)
    (ht.rational_weight hk he hi hn (hj.centered z) (less_count hc hle))

open Polynomial in
theorem Piece.rational_isolate [CharZero K] [IsAlgClosed K] {z : K} {f : Polynomial K}
    {r : ℕ} (h : Piece P Q B R (r*m) N)
    (hb : border B = f^r) (hf : f.Monic) (hd : f.natDegree = m) (hz : f.IsRoot 0)
    (hr : 0 < r) (hn : z ≠ 0) (hw : f.rootMultiplicity z = k) (hk : 0 < k)
    (hi : i+2*E < N) (hj : RationalSource P Q E F c)
    (hs : ∀ t : K, t ≠ z → 0 < f.rootMultiplicity t →
      c*↑(r*f.rootMultiplicity t:ℕ) ≤ E ∧ ((E:ℤ)+i-F)*↑(r*f.rootMultiplicity t:ℕ) < E) :
    Value (center z P) (center z Q) (r*k) N i (entry R i (r*m-1)) := by
  obtain ⟨w,he,hl⟩ := h.gather hb hf hd hz hr (i := i) (by omega)
    (xs := [z]) (by simp [hn.symm]) (by intro t ht; rwa [List.mem_singleton.mp ht,hw]) (by
      intro t ht ht' v hv
      obtain ⟨h₁,h₂⟩ := hs t (by simpa using ht') ht
      obtain ⟨_,_,hR,hB,rfl⟩ := hv
      by_contra hx
      exact h₂.not_ge (hR.rational_weight (Nat.mul_pos hr ht) hB hi hx (hj.centered t) h₁))
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at he
  simpa only [hw,he] using hl z (by simp)

end J2.Residue
