module

public import J2.FiveRows.Scale
public import J2.Check.Monic

/-! # A place over 199 for every solution of the cubic angle -/

@[expose] public section
noncomputable section
namespace J2.FiveRows
open Polynomial Good IsLocalRing

variable {K : Type*} [Field K] {T U : Board K} {f : K[X]} {b t u z : K}
    {r k m n : ℕ}
variable {x : K} {O : ValuationSubring K}

def cubic : List ℤ := [-2700,550,-40]

open Check.Packed in
theorem irreducible : Irreducible (monicVal (X : ℤ[X]) cubic) := by
  obtain ⟨hm,hd⟩ := monic_degree cubic
  apply irreducible_of_no_fixed (by decide : Nat.Prime 7) hm (by rw [hd]; decide)
  intro K _ _ x hx n hn hle
  rw [monic_eval] at hx
  have hf : Encodes x (monicWord 7 cubic) 0 := hx ▸ monic_ok (by decide : 0 < 7) x cubic
  rw [hd] at hle
  change n ≤ 1 at hle
  obtain rfl : n = 1 := by omega
  exact not_fixed (by decide) hf (by decide +kernel :
    testFixed 7 1 (monicWord 7 cubic) 394754 393985 1539 [(328453,198145),(256,6)] = true)

set_option maxRecDepth 4096 in
open Check.Packed in
theorem place [CharZero K] (h : FiveSimple.cubic x = 0) :
    ∃ O : ValuationSubring K, CharP (ResidueField O) 199 ∧ Red O x 40 := by
  obtain ⟨O,hO,hx⟩ := at_prime (b := x) (r := 40) (c := 5) (by decide : Nat.Prime 199)
    (by decide) irreducible (by
      norm_num [monicVal,cubic]
      unfold FiveSimple.cubic at h
      linear_combination 25*h) (by decide +kernel)
  exact ⟨O,hO,by simpa using hx⟩

theorem nonzero_nat [CharP K 199] (hn : ¬199 ∣ n) : (n:K) ≠ 0 := by
  rwa [Ne,CharP.cast_eq_zero_iff K 199]

theorem coefficients [CharZero K] [CharP (ResidueField O) 199] (hx : Red O x 40) :
    Red O (FiveSimple.middle x) 13 ∧ Red O (FiveSimple.last x) 115 := by
  let φ := ZMod.castHom (dvd_refl 199) (ResidueField O)
  constructor
  · apply ((((Red.ofNat O 13).mul (hx.pow 2)).sub ((Red.ofNat O 40).mul hx)).add
      (Red.ofNat O 60)).solve (Red.ofNat O 12)
    · simpa using nonzero_nat (K := ResidueField O) (n := 12) (by decide)
    · unfold FiveSimple.middle FiveSimple.disc; ring
    simpa only [map_mul,map_sub,map_add,map_pow,map_ofNat] using congrArg φ
      (by decide : (12:ZMod 199)*13 = 13*40^2-40*40+60)
  apply ((hx.sub (Red.one O)).mul ((((Red.ofNat O 10).mul (hx.pow 2)).sub
    ((Red.ofNat O 40).mul hx)).add (Red.ofNat O 60))).solve (Red.ofNat O 24)
  · simpa using nonzero_nat (K := ResidueField O) (n := 24) (by decide)
  · unfold FiveSimple.last FiveSimple.disc; ring
  simpa only [map_mul,map_sub,map_add,map_pow,map_ofNat,map_one] using congrArg φ
    (by decide : (24:ZMod 199)*115 = (40-1)*(10*40^2-40*40+60))

end J2.FiveRows
