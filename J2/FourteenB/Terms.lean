module

public import J2.FourteenB.Diagram

/-! # Two cancellations shared by the merged and separated quartics -/

@[expose] public section
noncomputable section
namespace J2.FourteenB
open Polynomial IsLocalRing Good LogBlock Fourteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
local notation "red" => residue O
local notation "E" => ResidueField O
variable {s : Setup O} {P Q U V A B : O[X]} {a b c d ρ : O} {t : ResidueField O} {i j k n m e : ℕ}
variable {u v x y z l τ : O} {r : Gauge O 2200}
variable {D : ℕ} {B T : ResidueField O}

def plus (W : O[X]) := response W 2+2*response W 4+3*response W 5
def central (W : O[X]) := response W 3+2*response W 4+response W 5

variable [CharP (ResidueField O) 5]

namespace Diagram
variable (h : Diagram s r D τ b l u v c)
include h

theorem one : red (s.w.coeff 1) = 1 := by
  let := r.char (by decide : 0 < 841) (by decide)
  obtain ⟨q⟩ := h.shared (by decide : 0 < 841) le_rfl
  have he := q.unit1
  rw [coeff_map,← map_ofNat (proj r.π 841),← map_mul,← map_one (proj r.π 841),← map_add] at he
  rw [cut_residue r.low (by decide) he,map_add,map_one,map_mul,r.residue h.small (by decide),
    mul_zero,add_zero]

theorem two (hb : Digit r 200 b B) : Digit r 200 (s.w.coeff 2) (4*B) := by
  let := r.char (by decide : 0 < 201) (by decide)
  obtain ⟨q⟩ := h.shared (by decide : 0 < 201) (by decide)
  have ht := hb.mul_left 4
  rw [map_ofNat] at ht
  apply ht.congr (by decide : 200 < 201)
  rw [← coeff_map,map_mul,map_ofNat (proj r.π 201),q.early2]

theorem first (hb : Digit r 200 b B) : Digit r 600 (plus s.w) (B^3) := by
  let := r.char (by decide : 0 < 601) (by decide)
  obtain ⟨q⟩ := h.shared (by decide : 0 < 601) (by decide)
  have ht := (hb.pow 3).mul_left (2*τ^2+4*τ^3)
  have hm : red (2*τ^2+4*τ^3) = 1 := by
    simp only [map_add,map_mul,map_pow,map_ofNat]
    rcases h.mark with he|he <;> rw [he]
    · linear_combination five E
    linear_combination 25*five E
  rw [hm,one_mul] at ht
  apply ht.congr (by decide : 600 < 601)
  simp only [plus,map_add,map_mul,map_ofNat,map_pow,← response_map]
  exact q.positive

theorem next (hb : Digit r 200 b B) : Digit r 800 (central s.w) (2*B^4) := by
  let := r.char (by decide : 0 < 801) (by decide)
  obtain ⟨q⟩ := h.shared (by decide : 0 < 801) (by decide)
  have ht := (hb.pow 4).mul_left (4*τ^2+3*τ^3)
  have hm : red (4*τ^2+3*τ^3) = 2 := by
    simp only [map_add,map_mul,map_pow,map_ofNat]
    rcases h.mark with he|he <;> rw [he]
    · linear_combination five E
    linear_combination 23*five E
  rw [hm] at ht
  apply ht.congr (by decide : 800 < 801)
  simp only [FourteenB.central,map_add,map_mul,map_ofNat,map_pow,← response_map]
  exact q.central

end Diagram

end J2.FourteenB
