module

public import J2.Twenty345.Balance.Frame
public import J2.GD.Flux.Transport

/-! # The three halves chart needs no further translation at a triple root -/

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

omit [CharZero K] [IsAlgClosed K] in
private theorem no_earlier (path : Shifts 2 3 4 3 P Q U V) (t : Tie U V 2 3 3 1 1) :
    U = P ∧ V = Q := by
  cases path with
  | refl => exact ⟨rfl,rfl⟩
  | push _ t₀ _ hs hz =>
    have := hs.after t₀ hz t
    have := t₀.ap
    omega

omit [IsAlgClosed K] in
private theorem direct (path : Shifts 2 3 4 3 P Q U V) (t : Tie U V 2 3 3 3 2)
    (hp : coeffX P 1 = 0) (hn : (border P).coeff 6 ≠ 0) :
    Tie P Q 2 3 3 3 2 := by
  cases path with
  | refl => exact t
  | @push W S H i z p t₀ _ hs hz =>
    have := hs.after t₀ hz t
    have := t₀.ap
    obtain rfl : i = 1 := by omega
    obtain ⟨rfl,rfl⟩ := no_earlier p t₀
    have ht := X_pow_dvd_iff.mp (Variation.layer t.first) 5 (by decide)
    rw [Variation.first_shift _ _ (by decide),hp,zero_add,ite_eq_left rfl,
      coeff_mul_C,coeff_derivative] at ht
    have hz : z = 0 := (mul_eq_zero.mp ht).resolve_left
      (mul_ne_zero hn (by norm_num))
    simpa [hz,shiftY] using t

theorem at_root (h : Input P Q R f J) (hp : coeffX P 1 = 0)
    (hz : f.rootMultiplicity z = 3) :
    Tie (center z P) (center z Q) 2 3 3 3 2 := by
  obtain ⟨U,V,path,_,t⟩ := (h.toData.chart hz (by decide)).forced
    (a := 3) (b := 2) (by decide +kernel) (by decide) rfl
  obtain ⟨F,hf,hF⟩ := order_factor h.monic.ne_zero z
  rw [hz] at hf
  exact direct path t (by rw [coeffX_center,hp,zero_comp])
    (by rw [show 6 = 2*3 by decide,centered_top h.first hf];exact pow_ne_zero _ hF)

omit [CharZero K] [IsAlgClosed K] in
theorem fourth_cell (hw : Bound (inward 3 2) U (-((3:ℤ)*6))) :
    X^4 ∣ coeffX U 3 ∧ (coeffX U 3).coeff 4 = (initialCol U 3 2 6).coeff 4 := by
  constructor
  · apply X_pow_dvd_iff.mpr
    intro i hi
    rw [coeffX_coeff]
    by_contra hn
    have := hw _ (MvPolynomial.mem_support_iff.mpr hn)
    rw [wt_inward,idx_left,idx_right] at this
    omega
  change _ = (border (Variation.angle 6 U)).coeff 4
  rw [← coeffX_zero,Variation.row (m := 6) hw,coeffX_coeff]
  exact (entry_zoom 3 (by decide : 0 < 2) U 3 4).symm

end J2.Twenty345.Reverse
