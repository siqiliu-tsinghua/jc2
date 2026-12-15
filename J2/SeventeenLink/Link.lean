module

public import J2.TwoFiftyTwo.Seventeen.Input
public import J2.Path.SideSeries

/-! # Location of the first residue on the side of slope five -/

@[expose] public section
noncomputable section
namespace J2.SeventeenLink
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W : Plane K} {z a e w J : K} {A B f p : K[X]}
    {n m i j l k : ℕ}

/-- On the crossing the first nonzero residue is the sixth coefficient.
The distance between the two sides is two, giving the shift 2·(63-41). -/
theorem detect (h : Face 2 3 6 2 21 P Q f J)
    (t : Seventeen.Marked 21 (center z P) (center z Q) (f.comp (X+C z)) J)
    (hp : Bound (inward ↑(2:ℕ) ↑(1:ℕ)) U (-((↑(2:ℕ):ℤ)*↑(42:ℕ))))
    (hq : Bound (inward ↑(2:ℕ) ↑(1:ℕ)) V (-((↑(2:ℕ):ℤ)*↑(63:ℕ))))
    (hu : reindex (inward ↑(2:ℕ) ↑(1:ℕ)) (-((↑(2:ℕ):ℤ)*↑(42:ℕ))) 1 U = P)
    (hv : reindex (inward ↑(2:ℕ) ↑(1:ℕ)) (-((↑(2:ℕ):ℤ)*↑(63:ℕ))) 1 V = Q)
    (hi : i ≤ 50) (hh : Value U V 42 400 i w) : w = 0 ↔ i < 50 := by
  by_cases he : i < 44
  · exact iff_of_true (hh.early (by decide) (by decide : 0 < 2) (by decide : 0 < 1)
      hp hq (by omega) (by decide)) (by omega)
  have hs := hh.next (by decide) (by decide : 0 < 2) (by decide : 0 < 1)
    hp hq (j := i-44) (M := 100) (by omega) (by decide)
  rw [hu,hv] at hs
  obtain ⟨T,R,hr,rfl⟩ := hs
  have ht := hr.border_of_degree (by decide) (h.monic.pow 2)
    (by rw [natDegree_pow,h.degree]) (one_ne_zero (α := K)) (by simpa using h.first)
  rw [← shift_entry hr.low (by decide) z,
    t.initial (hr.shift z) (by rw [border_center,border_center,ht,h.first]) (by omega)]
  omega

theorem link (h : Branch P Q H z 96 2 3 57 21 3 1 6 2 17)
    (s : PositiveSide P Q L 2 3 96 72 24 57 21 5 1 3 48 4)
    (hp : Top (axis 1) P 48) (hr : Fraction P Q 48 A R) (hn : A*slice P 48 ≠ 0) :
    slice R 47 ≠ 0 ∧ (A*slice P 48).rootMultiplicity 0 ≤ (slice R 47).rootMultiplicity 0+3 := by
  obtain ⟨a,e,J,ha,he,hf⟩ := Cover.face_coordinates h
  have hm := TwoFiftyTwo.seventeen_mark h (by decide)
    (by unfold TwoFiftyTwo.seventeenCorners; decide +kernel) hf
  obtain ⟨T,W,hw,h0,_,hsrc,hx⟩ :=
    s.expansion hp hr ha he (e := 53) rfl (N := 400) (by decide)
  have hu := s.first.bound
  have hv := s.second.bound
  rw [Nat.cast_one] at hu hv
  obtain ⟨h₁,h₂⟩ := hu.parent_gap a (m := 42) (d := 2) h.leading_left.bound rfl rfl
  obtain ⟨h₃,h₄⟩ := hv.parent_gap e (m := 63) (d := 2) h.leading_right.bound rfl rfl
  have ht (i : ℕ) (hi : i ≤ 50) : (slice W 47).coeff i = 0 ↔ i < 50 := by
    rw [slice_coeff]
    apply detect hf hm h₁ h₃ h₂ h₄ hi
    exact s.select ha he rfl rfl hw h0 hsrc (by decide) (by decide) hi (by decide)
      (by omega) (SideVanish.light (by decide))
  have h₅ : X^50 ∣ slice W 47 := X_pow_dvd_iff.mpr fun i hi => (ht i hi.le).mpr hi
  have h₆ : (slice W 47).coeff 50 ≠ 0 := mt (ht 50 le_rfl).mp (lt_irrefl _)
  obtain ⟨hs,hx⟩ := hx.ramified_order (by decide) hn (by decide : 50 < 400) h₅ h₆
  exact ⟨hs,by norm_num at hx; omega⟩

end J2.SeventeenLink
