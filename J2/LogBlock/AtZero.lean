module

public import J2.LogBlock.Order

/-! # Support and the reduced remainder at a fixed point -/

@[expose] public section
noncomputable section
namespace J2.LogBlock
open Polynomial IsLocalRing

variable {K R : Type*} [Field K] [CommRing R] {O : ValuationSubring K}
local notation "red" => residue O
local notation "E" => ResidueField O
variable {P Q U V A B : O[X]} {a b c ρ : O} {i j e n m : ℕ}

open Good

theorem collapse (ha : red a = 0) (P : O[X]) :
    (stretch a P).map red = C (red (P.coeff 0)) := by
  ext i
  rw [coeff_map,stretch_coeff,map_mul,map_pow,ha,coeff_C]
  split
  · subst i;rw [pow_zero,mul_one]
  rw [zero_pow (by omega),mul_zero]

variable [CharZero K]

/-- At a fixed point only indices congruent to four survive in the second polynomial. -/
theorem Block.support [CharP (ResidueField O) 5] (h : Block 1 P Q b U)
    (hi : ¬ 5 ∣ i+1) : 5 ∣ Q.coeff i := by
  obtain ⟨L,hl,_⟩ := h.reduced
  have hh := congrArg (fun p => Polynomial.coeff p i) hl
  simp only [Nat.cast_one,one_mul,pow_one,mul_assoc,← map_ofNat C (n:=4),
    ← map_ofNat C (n:=5),coeff_sub,coeff_C_mul,radial_coeff] at hh
  have hu : IsUnit (1-4*(i:O)) := by
    rw [← residue_ne_zero_iff_isUnit,map_sub,map_mul,map_one,map_ofNat,map_natCast]
    intro he
    apply hi
    rw [← CharP.cast_eq_zero_iff E 5,Nat.cast_add,Nat.cast_one]
    have hz : (5:E) = 0 := by simpa using CharP.cast_eq_zero E 5
    linear_combination he+i*hz
  apply hu.dvd_mul_left.mp
  exact ⟨L.coeff i,by linear_combination hh⟩

theorem Block.fixed_residue [CharP (ResidueField O) 5] (h : Block 1 P Q b U)
    (hi : ¬ 5 ∣ i+1) : (Q.map red).coeff i = 0 := by
  have hz : (5:E) = 0 := by simpa using CharP.cast_eq_zero E 5
  obtain ⟨x,hx⟩ := h.support hi
  rw [coeff_map,hx,map_mul,map_ofNat,hz,zero_mul]

theorem Zoom.remainder (z : Zoom e P Q b U) :
    ∃ k : E, z.F.map red ∣ X^e*derivative (z.F.map red)*z.G.map red-C k := by
  obtain ⟨L,_,hl⟩ := z.block.reduced
  have he := congrArg (Polynomial.map red) hl
  rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_pow,map_X,
    ← derivative_map,Polynomial.map_mul,Polynomial.map_mul,map_C,collapse z.rz,← map_mul] at he
  exact ⟨_, -(L.map red),by linear_combination he⟩

theorem Zoom.four [CharP (ResidueField O) 5] (z : Zoom 1 P Q b U)
    (hd : Q.natDegree = 4) : z.G.map red = X^4 := by
  have hg := z.second.monic.map red
  have hq : (z.G.map red).natDegree = 4 := by
    rw [z.second.monic.natDegree_map,z.second.size,hd]
  ext i
  rw [coeff_X_pow]
  rcases lt_trichotomy i 4 with hi|rfl|hi
  · rw [ite_eq_right hi.ne]
    exact z.block.fixed_residue (by omega)
  · rw [ite_eq_left rfl,← hq,hg.coeff_natDegree]
  rw [ite_eq_right hi.ne',coeff_eq_zero_of_natDegree_lt (hq.trans_lt hi)]

end J2.LogBlock
