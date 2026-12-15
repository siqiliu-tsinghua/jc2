module

public import J2.ElevenAdic.Moments
public import J2.Check.Labels

/-! # Prime labels shared by the edge and the centered quadratic constraints -/

@[expose] public section
noncomputable section
namespace J2.ElevenAdic
open Polynomial GD Good ElevenFive IsLocalRing

variable {K : Type*} [Field K] {j k i m n : ℕ} {f g : K[X]} {J a : K}
variable {O : ValuationSubring K}
local notation "E" => ResidueField O
local notation "red" => residue O

namespace Zoom

variable (h : Zoom O j k)

def raw (i : ℕ) : O :=
  if i < 12 then h.F i
  else if i < 31 then h.G (i-12)
  else if i = 31 then h.param 0
  else if i = 32 then h.param 1
  else if i = 33 then h.param 2
  else h.param 3*h.s.J

def var (i : ℕ) : O := h.raw (Check.decode i)

def env (i : ℕ) : E := red (h.var i)

theorem slot (hi : i < 512) : Check.value h.var (Check.label i) = h.raw i :=
  Check.value_label _ hi

theorem slot_red (hi : i < 512) :
    Check.value h.env (Check.label i) = red (h.raw i) :=
  Check.value_label (fun i => red (h.raw i)) hi

theorem slotU (hi : i < 12) : Check.value h.env (Check.label i) = h.U i := by
  rw [slot_red _ (by omega),raw,ite_eq_left hi,U]

theorem slotV (hi : i < 19) : Check.value h.env (Check.label (12+i)) = h.V i := by
  rw [slot_red _ (by omega),raw,ite_eq_right (by omega),ite_eq_left (by omega),
    Nat.add_sub_cancel_left,V]

theorem slotJ : Check.value h.env (Check.label 34) = h.mass :=
  h.slot_red (by decide)

end Zoom

def slots (j k : ℕ) : List ℕ :=
  (((List.range 12).erase j) ++ ((List.range 19).erase k).map (12+·) ++
    [31,32,33,34]).map Check.label

theorem Zoom.impossible (h : Zoom O j k)
    (hz : ∀ x ∈ slots j k, Check.value h.env x = 0) : False := by
  apply h.contradiction
  · intro i hi
    change h.U i = 0
    by_cases ht : i < 12
    · rw [← h.slotU ht]
      apply hz
      simp only [slots,List.mem_map,List.mem_append]
      refine ⟨i,.inl (.inl ?_),rfl⟩
      rw [List.mem_erase_of_ne hi,List.mem_range]
      exact ht
    exact h.U_off (by omega)
  · intro i hi
    change h.V i = 0
    by_cases ht : i < 19
    · rw [← h.slotV ht]
      apply hz
      simp only [slots,List.mem_map,List.mem_append]
      refine ⟨12+i,.inl (.inr ⟨i,?_,rfl⟩),rfl⟩
      rw [List.mem_erase_of_ne hi,List.mem_range]
      exact ht
    exact h.V_off (by omega)
  · have ha (i : ℕ) (hi : i ∈ [31,32,33,34]) : red (h.raw i) = 0 := by
      have ht : i < 512 := by simp at hi; omega
      rw [← h.slot_red ht]
      apply hz
      exact List.mem_map.mpr ⟨i,List.mem_append_right _ hi,rfl⟩
    intro i
    fin_cases i
    · exact ha 31 (by decide)
    · exact ha 32 (by decide)
    · exact ha 33 (by decide)
    have he : red (h.param 3*h.s.J) = 0 := ha 34 (by decide)
    rw [map_mul] at he
    exact (mul_eq_zero.mp he).resolve_right h.s.unit

end J2.ElevenAdic
