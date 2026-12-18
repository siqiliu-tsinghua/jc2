module

public import J2.Twenty345.Balance.Direct

/-! # Reading the fourth cell in the original third row at all five triple roots -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Reverse
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

open Poles Minors Residue
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R B U V : Plane K} {J z w : K} {f A D : K[X]} {T : ℕ → Plane K}
    {i j n k d N : ℕ} {M : ℕ → K[X]} {I H : Fin 3 → ℕ} {c : ℤ}
variable {o : Bud K} {G H' S : Plane K} {v t : K}
open MvPolynomial renaming C → mc
variable {a b u p q r : K} {F W L : K[X]} {α : K → K}

structure Record (P Q : Plane K) (f : K[X]) (J : K) (α : K → K) : Prop where
  points : Spots P Q f J (fun _ => 0) α
  cells : ∀ z, f.rootMultiplicity z = 3 →
    X^4 ∣ (coeffX P 3).comp (X+C z) ∧
    ((coeffX P 3).comp (X+C z)).coeff 4 = 2*α z*amplitude f 3 z^2

omit [CharZero K] [IsAlgClosed K] in
private theorem head_six (b : K) :
    (OneFifty.six (C b)).coeff 4 = 8*b := by
  norm_num [OneFifty.six,coeff_add,coeff_mul_X_pow',coeff_ofNat_mul,coeff_C,coeff_X_pow,← map_pow]

theorem record (h : Input P Q R f J) (hp : coeffX P 1 = 0) :
    ∃ α, Record P Q f J α := by
  have hh (z : K) : ∃ b : K, ∀ α : K → K, α z = b → f.rootMultiplicity z = 3 →
      Spot P Q f J z 0 α ∧ X^4 ∣ (coeffX P 3).comp (X+C z) ∧
        ((coeffX P 3).comp (X+C z)).coeff 4 = 2*α z*amplitude f 3 z^2 := by
    by_cases hz : f.rootMultiplicity z = 3
    · have t := at_root h hp hz
      have hc : Carry (center z P) (center z Q) (center z P) (center z Q) 0 0 := by
        intro G m N i v _ hv
        simpa using hv
      obtain ⟨b,hb,hs⟩ := h.spot_at hz .refl (h.toData.chart hz (by decide)) t hc
      refine ⟨b,fun α ha _ => ⟨hs _ ha,?_⟩⟩
      obtain ⟨hl,he⟩ := fourth_cell t.first
      rw [← coeffX_center]
      refine ⟨hl,?_⟩
      have ht := congrArg (fun A : K[X] => A.coeff 4) hb.first
      rw [coeff_ofNat_mul,coeff_C_mul,head_six] at ht
      rw [he,ha]
      linear_combination ht/4
    exact ⟨0,fun _ _ hj => (hz hj).elim⟩
  choose α hα using hh
  exact ⟨α,fun z hz => (hα z α rfl ((mem_group (by decide)).mp hz)).1,
    fun z hz => (hα z α rfl hz).2⟩

end J2.Twenty345.Reverse
