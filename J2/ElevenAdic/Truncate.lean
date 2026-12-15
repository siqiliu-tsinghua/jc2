module

public import J2.ElevenAdic.Slots
public import J2.Check.Filtered.Readout

/-! # Truncation at a centered scale and extraction of the first surviving term -/

@[expose] public section
noncomputable section
namespace J2.ElevenAdic
open Polynomial GD Good ElevenFive IsLocalRing

variable {K : Type*} [Field K] {j k i m n : ℕ} {f g : K[X]} {J a : K}
variable {O : ValuationSubring K}
local notation "E" => ResidueField O
local notation "red" => residue O

open Check.Filtered

theorem push_value {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (v : ℕ → R) (m : ℕ) : φ (Check.value v m) = Check.value (φ ∘ v) m := by
  simp only [Check.value,apply_ite φ,map_zero,map_list_prod,List.map_map]

theorem push_eval {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (v : ℕ → R) (s : Check.Sum) : φ (Check.eval v s) = Check.eval (φ ∘ v) s := by
  induction s with
  | nil => exact map_zero φ
  | cons a s ih =>
    rw [Check.eval,map_add,map_mul,map_intCast,push_value,ih,Check.eval]

namespace Zoom

variable (h : Zoom O j k)

abbrev kernel : Ideal O := Ideal.span {h.ρ^cutoff j}
abbrev Trunc := O ⧸ h.kernel
abbrev φ : O →+* h.Trunc := Ideal.Quotient.mk h.kernel
def point : Point h.Trunc := ⟨h.φ h.ρ,h.φ ∘ h.var⟩

theorem nilpotent : h.point.z^cutoff j = 0 := by
  change (h.φ h.ρ)^cutoff j = 0
  rw [← map_pow,φ,Ideal.Quotient.eq_zero_iff_mem,kernel,Ideal.mem_span_singleton]

theorem char : CharP h.Trunc 29 := by
  have : Nontrivial h.Trunc := by
    apply Ideal.Quotient.nontrivial_iff.mpr
    rw [kernel,Ne,Ideal.span_singleton_eq_top,← residue_ne_zero_iff_isUnit,map_pow,h.rz,
      zero_pow (show cutoff j ≠ 0 by unfold cutoff; split <;> decide)]
    simp
  apply (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 29)).mpr
  have ht : h.φ h.ρ^height j k = 0 := pow_eq_zero_of_le h.s.index.precision h.nilpotent
  simpa [map_ofNat,ht] using congrArg h.φ h.source

theorem read (hi : i < cutoff j) (s : Check.Sum) (b : h.Trunc)
    (he : h.point.z^i*Check.eval h.point.vars s + h.point.z^(i+1)*b = 0) :
    Check.eval h.env s = 0 := by
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective b
  let u := Check.eval h.var s + h.ρ*y
  have hu : h.φ (h.ρ^i*u) = 0 := by
    rw [map_mul,map_pow]
    unfold u
    rw [map_add,map_mul,push_eval,mul_add,← mul_assoc,← pow_succ]
    exact he
  obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hu)
  have hh : u = h.ρ^(cutoff j-i)*z := by
    apply mul_left_cancel₀ (pow_ne_zero i h.nz)
    rw [hz,← mul_assoc,← pow_add,Nat.add_sub_of_le hi.le]
  have ht := congrArg red hh
  unfold u at ht
  change Check.eval (red ∘ h.var) s = 0
  simpa only [map_add,map_mul,map_pow,h.rz,zero_pow (by omega : cutoff j-i ≠ 0),
    zero_mul,add_zero,push_eval] using ht

end Zoom

end J2.ElevenAdic
