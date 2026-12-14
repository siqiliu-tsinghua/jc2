module

public import J2.Moment.Ratio

/-! # Residue order and its equality case for a divisible source -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.Moment
open Residue

variable {K : Type*} [Field K] {P Q B R : Plane K} {E F i k N : ℕ} {c : ℤ}

theorem Ratio.endpoint [CharZero K] (h : Piece P Q B R k N) (hk : 0 < k)
    (hi : i < N) (hr : entry R i (k-1) ≠ 0) (hj : Ratio P Q E F c)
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
theorem Ratio.weight [CharZero K] [IsAlgClosed K] (h : Piece P Q B R k N)
    (hk : 0 < k) (he : border B = Polynomial.X^k) (hi : i+2*E < N)
    (hr : entry R i (k-1) ≠ 0) (hj : Ratio P Q E F c) (hc : c*k ≤ E) :
    (E:ℤ) ≤ ((E:ℤ)+i-F)*k := by
  by_contra! hh
  induction k using Nat.strong_induction_on generalizing P Q B R N i E F c with
  | h k ik =>
    induction E using Nat.strong_induction_on generalizing P Q B R N i F c with
    | h E id =>
      have hE := Nat.pos_of_ne_zero (Ratio.endpoint h hk (by omega : i < N) hr hj hc hh)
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
      have hneq := Ratio.endpoint h' hk hi' hr' hj' hc' hh'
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

theorem endpoint [CharZero K] (h : Piece P Q B R k N) (hk : 0 < k)
    (hi : i < N) (hr : entry R i (k-1) ≠ 0) (hj : Power P Q E F c)
    (hc : c*k ≤ E) (hh : ((E:ℤ)+i-F)*k < E) (he : E = 0) : False :=
  Ratio.endpoint h hk hi hr hj.as_ratio hc hh he

theorem weight [CharZero K] [IsAlgClosed K] (h : Piece P Q B R k N)
    (hk : 0 < k) (he : border B = Polynomial.X^k) (hi : i+2*E < N)
    (hr : entry R i (k-1) ≠ 0) (hj : Power P Q E F c) (hc : c*k ≤ E) :
    (E:ℤ) ≤ ((E:ℤ)+i-F)*k :=
  Ratio.weight h hk he hi hr hj.as_ratio hc

theorem sharp [CharZero K] [IsAlgClosed K] (h : Piece P Q B R k N)
    (hk : 0 < k) (he : border B = Polynomial.X^k) (hi : i+2*E < N)
    (hr : entry R i (k-1) ≠ 0) (hj : Power P Q E F c) (hc : c*k ≤ E)
    (hE : 0 < E) (hh : ((E:ℤ)+i-F)*k = E) :
    Bound (inward 1 1) P (-(k:ℤ)) := by
  have hs := h.starts hk he (by omega)
  have h₁ : k ≤ E := by
    have ht : 0 < (E:ℤ)+i-F := pos_of_mul_pos_left
      (hh.symm ▸ Int.natCast_pos.mpr hE) (Int.natCast_nonneg k)
    have := mul_le_mul_of_nonneg_right (show 1 ≤ (E:ℤ)+i-F by omega) (Int.natCast_nonneg k)
    omega
  obtain ⟨a,b,ha,hb,hle,hw,ht⟩ := slope hs hk hE
  suffices b ≤ a by
    simpa using weaken hw hb (u := 1) (v := 1) (by omega)
  rcases hle.eq_or_lt with heq|hlt
  · exact Nat.le_of_mul_le_mul_right (heq.symm ▸ Nat.mul_le_mul_left b h₁) hk
  obtain ⟨hcop,hwide⟩ := ht hlt
  have hN := shift_precision hi hb hle
  have hi' : b*i+a*(k-1) < b*N-a*k := by omega
  have h₁' := Nat.mul_lt_mul_of_pos_left (by omega : E < N) hb
  have h' := h.zoom hk he ha hb hw (show a*k+(b*N-a*k) ≤ b*N by omega)
  have hr' : entry (Residue.zoom a b R) (b*i+a*(k-1)) (k-1) ≠ 0 := by
    rw [entry_zoom a hb]; exact hr
  have hj' := hj.change (by simpa using less_count hc hk) hle hw
  have hc' := shift_excess hc hle
  obtain ⟨z,l,U,W,hl,hk',hz,h'',he',hr''⟩ := h'.pole hk hi' hr'
  have hwt := weight h'' hl he' hN hr'' (hj'.centered z) (less_count hc' hk')
  have heq : ((↑(b*E-a*k:ℕ):ℤ)+↑(b*i+a*(k-1):ℕ)-↑(b*F:ℕ))*k = ↑(b*E-a*k:ℕ) := by
    rw [Nat.cast_sub hle,Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_mul,
      Nat.cast_mul,Nat.cast_sub hk,Nat.cast_one,Nat.cast_mul]
    linear_combination (b:ℤ) * hh
  have htpos := pos_of_mul_pos_left (heq.symm ▸ Int.natCast_pos.mpr (Nat.sub_pos_of_lt hlt))
    (Int.natCast_nonneg k)
  have heql : l = k := hk'.antisymm (Int.ofNat_le.mp
    (le_of_mul_le_mul_left (heq.le.trans hwt) htpos))
  rw [heql] at hz
  rw [integer_of_full hs hk ha hb hcop hwide hw hz]
  exact ha

end J2.Moment
