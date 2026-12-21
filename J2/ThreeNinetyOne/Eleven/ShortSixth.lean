module

public import J2.ThreeNinetyOne.Eleven.ShortFlow

/-! # Radial estimates at indices thirty-four and thirty-six of the sixth power -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Short

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Septic
local notation "L" => Good.linear

variable {δ : K} {P Q : Polynomial (ResidueField O)}
open Tangent

variable {x : ℕ → ResidueField O}

variable {ε : K} {W : Polynomial (ResidueField O)} {N : K[X]} {β : K}

namespace Sixth

def response (a : K) (h : K[X]) := C 6*(divided a h*h^5)

theorem value (a : K) (h : K[X]) (i : ℕ) :
    (response a h).coeff (i+1) = 7⁻¹*(4*(i+1:K)*(h^6).coeff (i+1) +
      a*(4*(i:K)-6)*(h^6).coeff i) := by
  have he : response a h =
      C (7:K)⁻¹*(4*(L a*GD.radial (h^6))-6*(C a*(X*h^6))) := by
    simp only [response,divided,drift,GD.radial,derivative_pow,C_eq_natCast,map_ofNat]
    norm_num
    ring
  rw [he,coeff_C_mul,coeff_sub,coeff_ofNat_mul,coeff_ofNat_mul,
    Good.linear,add_mul,one_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_X_mul,
    coeff_C_mul,coeff_X_mul,radial_coeff,radial_coeff]
  push_cast
  ring

theorem bound (hh : CoeffBound O v offSeven h) (hr : CoeffBound O v afterSeven (divided a h)) :
    CoeffBound O v afterSeven (response a h) :=
  (hr.carry (hh.pow 5)).scale (Red.ofNat O 6).mem

variable [CharZero K] [CharP (ResidueField O) 7]
  (hh : CoeffBound O v offSeven h) (hr : CoeffBound O v afterSeven (divided (v*β) h))
include hh hr

theorem lower (hv : Red O v 0) (hb : Red O β 1) : (7:K)⁻¹*(h^6).coeff 34 ∈ O := by
  have hi := (bound hh hr).integral (33+1) (by decide)
  rw [value] at hi
  have hn := (Red.ofNat O 136).inv (char_ne 136 (by decide))
  convert mul_mem hn.mem (sub_mem hi (mul_mem (mul_mem (Red.ofNat O 18).mem (hv.mul hb).mem)
    ((hh.pow 6).integral 33 (by decide)))) using 1
  norm_num
  ring

theorem upper (hv : Red O v 0) (hn : v ≠ 0) (hb : Red O β 1) (hu : h.coeff 0 = 1)
    (hf : Cong7 O (front v h 1) (2*β)) :
    v⁻¹*(7⁻¹*high3 h.coeff 2) ∈ O := by
  have hi := (bound hh hr).div (35+1) (by decide) (by unfold afterSeven; decide)
  rw [value] at hi
  have hm := lower hh hr hv hb
  have he := (Red.ofNat O 4).inv (char_ne 4 (by decide))
  have h₂ := hh.div 2 (by decide) (by unfold offSeven; decide)
  have hx := add_mem (mul_mem (Red.ofNat O 116).mem hf.elim) (mul_mem (Red.ofNat O 14).mem hb.mem)
  convert mul_mem he.mem (add_mem (add_mem hi (mul_mem hx ((hh.pow 6).integral 35 (by decide))))
    (mul_mem (mul_mem (Red.ofNat O 88).mem h₂) hm)) using 1
  simp only [high3,pow6_eq]
  norm_num [acc,hu,front,coeff_dilate]
  field_simp
  ring

end Sixth

end Short

end J2.ThreeNinetyOne.Eleven
