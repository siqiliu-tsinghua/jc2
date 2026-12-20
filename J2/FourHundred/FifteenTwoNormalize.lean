module

public import J2.FourHundred.FifteenTwoGaps
public import J2.FourHundred.FifteenTwoCut
import J2.FourHundred.FifteenTwoSeventh

/-! # The surviving coefficients after removing the fourth row -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.FifteenTwo.Jet
open Polynomial Residue TwoForty.First

variable {K : Type*} [Field K] {P Q U V : Plane K} {a b c d e f k u v J : K}
  {A B G H : K[X]} {m i j n : ℕ}

def gap (j : ℕ) := j = 1 ∨ j = 2 ∨ j = 4

theorem gap_top : SeparatedRow gap 7 := by
  unfold SeparatedRow gap
  constructor
  · decide
  intros; omega

theorem gap_lower (j : ℕ) (_ : j < 7) (hj : gap j) : SeparatedRow gap j := by
  unfold SeparatedRow gap at *
  constructor
  · omega
  intros; omega

structure Expansion (P Q : Plane K) (b k : K) : Prop where
  small : border P = sm b
  large : border Q = lg b
  vanish : ∀ j < 7, gap j → coeffX P j = 0 ∧ coeffX Q j = 0
  left : coeffX P 7 = term 7 k+term 2 (k*b/22)
  right : ∃ c d, coeffX Q 7 =
    term 16 (5*k/2)+term 11 (85*k*b/22)+term 6 d+term 1 c

variable [CharZero K]

theorem fourth (h : Data P Q J) (hb : b ≠ 0) (hp : border P = sm b) (hq : border Q = lg b) :
    coeffX P 4 = 0 ∧ ∃ e : K, coeffX Q 4 = C e*border P^2 := by
  obtain ⟨h₁,g₁,h₂,g₂⟩ := flat h hb hp hq
  have t := bracket_row h (D:=fun j => j = 1 ∨ j = 2) (i:=4)
    ⟨by decide,fun _ _ _ => by omega⟩
    (by rintro _ _ (rfl|rfl) <;> assumption)
    (by rintro _ _ (rfl|rfl) <;> assumption)
  have hu := h.small.row6_4
  have hv := h.large.row15_4
  rw [hp,hq,hu,hv] at t
  obtain ⟨ha,hc,hd⟩ := solve4 hb t
  refine ⟨by rw [hu,ha,term_zero],entry Q 4 12,?_⟩
  rw [hv,hc,hd,hp]
  simp only [sm,term,map_mul,map_pow,map_one,map_ofNat]
  ring

theorem normalize (h : Data P Q J) (hb : b ≠ 0) (hp : border P = sm b) (hq : border Q = lg b)
    (hk : entry P 7 7 = k) : ∃ e : K, Expansion P (cut P Q e) b k := by
  obtain ⟨ha,e,he⟩ := fourth h hb hp hq
  have u := cut_data h e
  have hw : border (cut P Q e) = lg b := cut_border.trans hq
  obtain ⟨h₁,g₁,h₂,g₂⟩ := flat u hb hp hw
  have hv (j : ℕ) (_ : j < 7) (hj : gap j) :
      coeffX P j = 0 ∧ coeffX (cut P Q e) j = 0 := by
    rcases hj with rfl|rfl|rfl
    · exact ⟨h₁,g₁⟩
    · exact ⟨h₂,g₂⟩
    · exact ⟨ha,cut_four he⟩
  have hl := h.small.row6_7
  have hr := u.large.row15_7
  have t := bracket_row u gap_top (fun j hj a => (hv j hj a).1) (fun j hj a => (hv j hj a).2)
  rw [hk] at hl
  rw [hp,hw,hl,hr] at t
  obtain ⟨hc,hf,hd⟩ := solve7 hb t
  rw [hc] at hl
  rw [hf,hd] at hr
  exact ⟨e,hp,hw,hv,hl,_,_,hr⟩

end J2.FourHundred.FifteenTwo.Jet
