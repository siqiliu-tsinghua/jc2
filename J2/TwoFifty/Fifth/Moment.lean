module

public import J2.TwoFifty.Fifth.Last

/-! # Truncating the lifted moments and reading the three missing coefficients -/

@[expose] public section
noncomputable section
namespace J2.TwoFifty.Fifth
open Fold Residue

variable {K : Type*} [Field K] {P Q S : Plane K} {J z : K} {γ : ℤ} {n r u k m : ℕ}

def stage (γ : ℤ) : Stage := if γ = 1 then .plain else .split

def part (z : K) (u n : ℕ) (P : Plane K) := scale (z^n)⁻¹ 1 1 (read u P)

theorem part_base (hz : z ≠ 0)
    (h : border P = Polynomial.X^u*(Polynomial.X+Polynomial.C z)^n) : part z u n P 0 0 = 1 := by
  have ht : At u 0 0 0 u := by unfold At; omega
  simp [part,scale,ht.read_eq,TwoTwentyFive.Full.base h,hz]

theorem part_ne (h : part z u n P k m ≠ 0) : read u P k m ≠ 0 := by
  intro he
  simp [part,scale,he] at h

def moment (z : K) (n : ℕ) (S : Plane K) : Series K := fun k m =>
  if 6*k < precision n+m then part z (4*n+4) n S k m else 0

theorem moment_row (hs : Lower (4*n+4) S) (hq : Lower 40 Q) (hn : border Q ≠ 0)
    (hd : x K^(precision n) ∣ y K^40*Q^n-S^10) (ht : 6*k < precision n+m) :
    Fold.row (moment z n S) (part z 40 10 Q) (coeffs (logWeight 10 n)) k m = 0 := by
  have he : Fold.row (part z (4*n+4) n S) (part z 40 10 Q) (coeffs (logWeight 10 n)) k m = 0 := by
    unfold part
    rw [scaled,log_zero (s := 10) (n := n) hs hq hn hd ht,zero_mul]
  rw [← he]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  by_cases hh : part z 40 10 Q (k-a) (m-b) = 0
  · rw [hh,mul_zero,mul_zero]
  have hh' := (of_read (part_ne hh)).1
  have := Finset.mem_range.mp ha
  rw [moment,ite_eq_left (by omega)]

variable [CharZero K] [IsAlgClosed K]

theorem Ready.sparse (h : Ready P Q z J γ) (hr : Root (stage γ) r)
    (hs : border S = Polynomial.X^(4*power r+4)*(Polynomial.X+Polynomial.C z)^power r)
    (hl : Level (dir 1 γ) S (5*power r+4))
    (hd : x K^(precision (power r)) ∣ y K^40*Q^power r-S^10)
    (hm : m ≤ 6) (ht : moment z (power r) S k m ≠ 0) : cell (stage γ) r k m = true := by
  unfold moment at ht
  split at ht
  case isFalse => exact (ht rfl).elim
  rename_i hq
  have hv := part_ne ht
  have hw := of_read hv
  have he : r = 2 ∨ r = 1 ∨ r = 8 := by unfold Root at hr; tauto
  have hb : height r = 4*power r+4 := by rcases he with rfl|rfl|rfl <;> rfl
  have ht' : power r ≤ 4 := by rcases he with rfl|rfl|rfl <;> decide
  have ha : stage γ = .plain → k ≤ power r := by
    intro hγ
    simp [stage] at hγ
    subst γ
    rw [show 5*power r+4 = 4*power r+4+power r by omega] at hl
    exact le_of_not_gt fun hi => hv (off hl hi)
  have hh : stage γ = .split → γ = 2 ∧ ¬∃ b, PureRow (dir 1 2) Q 50 b := by
    intro hγ
    rcases h.edge.which with h'|h'
    · simp [stage,h'] at hγ
    exact h'
  unfold At at hw
  refine cell_spec.mpr ⟨.inr (.inr hr),by omega,by omega,by omega,.inr (.inr hq),ha,
    by omega,by omega,by omega,?_,?_,by unfold stage; split <;> simp⟩
  · rintro ⟨rfl,rfl,rfl⟩
    rcases h.edge.which with hγ|⟨rfl,h'⟩
    · exact absurd (ha (by simp [stage,hγ])) (by decide)
    rw [(show At (4*power 2+4) 3 6 12 3 by constructor <;> decide).read_eq] at hv
    exact hv (h.toPair.gap (n := 2) (u := 10) h.edge.right h' (by decide) (by decide) hs hl hd
      (by decide) (by decide) (by decide) (by decide))
  · intro hγ
    obtain ⟨rfl,h'⟩ := hh hγ
    constructor
    · rintro ⟨rfl,rfl,rfl⟩
      rw [(show At (4*power 2+4) 2 1 11 3 by constructor <;> decide).read_eq] at hv
      exact hv (h.toPair.gap (n := 2) (u := 11) h.edge.right h' (by decide) (by decide) hs hl hd
        (by decide) (by decide) (by decide) (by decide))
    · rintro ⟨rfl,rfl,rfl⟩
      rw [(show At (4*power 8+4) 4 3 21 3 by constructor <;> decide).read_eq] at hv
      exact hv (h.toPair.gap (n := 4) (u := 21) h.edge.right h' (by decide) (by decide) hs hl hd
        (by decide) (by decide) (by decide) (by decide))

theorem Ready.moments (h : Ready P Q z J γ) (r : ℕ) :
    ∃ F : Series K, (∀ k m, m ≤ 6 → F k m ≠ 0 → cell (stage γ) r k m = true) ∧
      (Root (stage γ) r → F 0 0 = 1 ∧ ∀ k m, 6*k < precision (power r)+m →
        Fold.row F (part z 40 10 Q) (coeffs (logWeight 10 (power r))) k m = 0) := by
  by_cases hr : Root (stage γ) r
  · have hn : 0 < power r := by rcases hr with rfl|⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
    obtain ⟨S,hs,hl,hb,hd⟩ := h.toFrame.lift h.edge.right (by have := h.edge.which; omega) hn
    refine ⟨_,fun _ _ => h.sparse hr hs hl hd,fun _ => ⟨?_,fun _ _ =>
      moment_row hb h.high (Approx.origin_start h.q h.zn).ne hd⟩⟩
    rw [moment,ite_eq_left (by unfold precision; omega)]
    exact part_base h.zn hs
  exact ⟨fun _ _ => 0,by simp,by simp [hr]⟩

end J2.TwoFifty.Fifth
