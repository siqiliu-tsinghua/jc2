module

public import J2.Orbit360.Layer4
public import J2.Orbit360.Reduce

/-! # The seven free coordinates detect every positive radial row -/

@[expose] public section
noncomputable section
namespace J2.Orbit360
open Polynomial Check

namespace Board
variable {K : Type*} [Field K] {P Q E G U L A : Plane K} {F D : K[X]}
    {J z p e : K} {σ : ℕ → K} {f g : Grid}
    {i j k l m n r s : ℕ}

open Packed

def free := [fi 1,fi 2,fi 3,fi 4,ui 2 3,ui 3 3,ui 4 3]

def smallTerms (c : Codes) := c.all fun t => free.any fun b => t.1 % b == 0

def covered (i : ℕ) := i < 50 || !active i || free.contains (label i) ||
  stage24.any fun r => r.1 == label i && smallTerms r.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem all_covered : (List.range 250).all covered = true := by decide +kernel

theorem small_eval (hz : ∀ x ∈ free, value σ x = 0) {c : Codes} (hc : smallTerms c = true) :
    Check.eval σ (unpack key c) = 0 := by
  induction c with
  | nil => rfl
  | cons t c ih =>
    obtain ⟨m,u⟩ := t
    rw [smallTerms,List.all_cons,Bool.and_eq_true,List.any_eq_true] at hc
    obtain ⟨b,hb,hb'⟩ := hc.1
    have hd : b ∣ m := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hb')
    obtain ⟨l,rfl⟩ := hd
    rw [unpack_cons,ih hc.2,value_mul,hz _ hb,zero_mul,zero_mul,zero_add]

theorem cover (h : Knows σ key stage24) (hz : ∀ x ∈ free, value σ x = 0)
    (hh : 50 ≤ i) (hi : i < 250) (ha : active i = true) : value σ (label i) = 0 := by
  have hx := List.all_eq_true.mp all_covered i (List.mem_range.mpr hi)
  simp only [covered,Bool.or_eq_true,decide_eq_true_eq,ha,Bool.not_true,Bool.false_eq_true,
    or_false,List.contains_iff_mem,List.any_eq_true,Bool.and_eq_true,beq_iff_eq] at hx
  rcases hx with (h₁|h₂)|⟨⟨l,c⟩,ht,he,hc⟩
  · omega
  · exact hz _ h₂
  change l = label i at he
  subst l
  exact (h _ ht).symm.trans (small_eval hz hc)

theorem relation_read : digits key 64 relation = [(1,8),(key,16),(key^2,15),(key^3,4),(key^4,2)] :=
  by decide +kernel

theorem solve [CharP K 19] (h : Solution σ system) (hz : angle (value σ key) = 0) :
    Knows σ key stage24 := by
  refine solved4 h ?_
  rw [relation_read]
  norm_num [Check.eval,value_pow,value_one]
  unfold angle at hz
  linear_combination hz

variable {O : ValuationSubring K} {δ : IsLocalRing.ResidueField O}
    {τ : ℕ → IsLocalRing.ResidueField O}

theorem Reduced.nonzero [CharP (IsLocalRing.ResidueField O) 19] (h : Reduced O F U J δ τ)
    (hm : ∀ i, 2 ≤ i → i ≤ 4 → entry U i 3 ∈ O) : δ ≠ 0 := by
  intro hd
  obtain ⟨i,hh,hi,ha,hi'⟩ := h.unit.resolve_left (not_not.mpr hd)
  have hb (n) (hn : n ≤ 4) (hp : 0 < n) : value τ (fi n) = 0 := by
    obtain ⟨_,_,he⟩ := h.base n hn
    rw [he,hd,zero_pow hp.ne',mul_zero]
  have hu (n) (hn : n ≤ 4) (hp : 2 ≤ n) : value τ (ui n 3) = 0 := by
    obtain ⟨_,hr⟩ := Good.Red.exists_of_mem (hm _ hp hn)
    rw [h.first n hn _ hr,hd,zero_pow (by omega : n ≠ 0),mul_zero]
  have hz : ∀ x ∈ free, value τ x = 0 := by
    simp only [free,List.mem_cons,List.not_mem_nil,or_false]
    rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;>
      first | exact hb _ (by decide) (by decide) | exact hu _ (by decide) (by decide)
  exact zero_ne_one ((cover (solve h.solution h.angle) hz hh hi ha).symm.trans hi')

end Board

end J2.Orbit360
