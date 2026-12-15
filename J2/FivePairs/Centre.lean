module

public import J2.FivePairs.Lift
public import J2.FivePairs.Angular

/-! # The weighted third error reads the normalized cubic discrepancy at zero -/

@[expose] public section
noncomputable section
namespace J2.FivePairs
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V T W G : Plane K} {J u v w p q z a b : K}
    {f g L : K[X]} {k D c m n i j l N : ℕ}

open Approx

open SevenPairs Opposite

open GD

def discrepancy (A : K[X]) := A.coeff 3-2*(A.coeff 9/3)*(A.coeff 6-3*(A.coeff 9/3)^2)-(A.coeff 9/3)^3

omit [CharZero K] [IsAlgClosed K] in
theorem weight_initial (b : K) : initialCol (weight b) 1 3 5 = X^5 := by
  obtain ⟨hq,hq'⟩ := MomentLead.quad (α := b) (by decide : 1 < 3)
  obtain ⟨hy,hy'⟩ := MomentLead.y K 1 3
  change initialCol ((quadWeight b)^2*y K) 1 3 (2*2+1) = _
  rw [((hq.inward_power 2).initial_mul hy).2,hq.initial_power,hq',hy']
  ring

omit [CharZero K] [IsAlgClosed K] in
theorem leading (ho : Split g L) {r : ℕ} (hp : border U = stem a g^r) :
    (border U).coeff (r*4) = (a^2*L.eval 0)^r := by
  have he : stem a g = (X-C (0:K))^4*(C (a^2)*expand K 2 L) := by
    rw [stem,ho.split,map_zero,sub_zero,mul_left_comm]
  have hh := centered_top hp he
  simpa [center,expand_eval] using hh

set_option maxHeartbeats 2400000 in
omit [IsAlgClosed K] in
theorem read_cube (hf : ∀ i, i ≠ 3 → i ≠ 6 → i ≠ 9 → f.coeff i = 0)
    (ht : f.coeff 9 = u) (hn : u ≠ 0)
    (hL : L.leadingCoeff = u^3)
    (h₉ : L.coeff 9 = (f^3).coeff 24) (h₆ : L.coeff 6 = (f^3).coeff 21)
    (he : L.coeff 3-(f^3).coeff 18 = v) :
    v = u^3*discrepancy (unitLeading L) := by
  simp only [show f^3 = f*f*f by ring,coeff_product,Finset.sum_range_succ] at h₉ h₆ he
  norm_num at h₉ h₆ he
  simp (disch := decide) only [hf,mul_zero,zero_mul,add_zero,zero_add,ht] at h₉ h₆ he
  rw [discrepancy,unitLeading,coeff_mul_C,coeff_mul_C,coeff_mul_C,hL,h₉,h₆,← he]
  field_simp
  ring

theorem Lift.centre (d : Lift P a b g T W) (s : Stage P Q a g) (ho : Split g L) :
    (border W).coeff 18 = (a^2*L.eval 0)^3*discrepancy (unitLeading (initialCol (lower P) 1 3 12)) := by
  have c := ho.zero s
  have t := TwoHundred.central_tie c
  have ha := start b c
  have hb := bound b c
  have hs := starts_pow ha d.eqn (by decide) (by decide)
  have ht := hs.power_bound ha (by decide) (by decide) hb ⟨W,d.eqn⟩ (by decide) (by decide)
  let F := initialCol T 1 3 9
  have hF : ∀ i, i ≠ 3 → i ≠ 6 → i ≠ 9 → F.coeff i = 0 := by
    intro i h₃ h₆ h₉
    rcases lt_or_ge 9 i with h|h
    · exact coeff_eq_zero_of_natDegree_lt ((hs.column_degree t.ap t.bp ht).trans_lt h)
    by_cases hz : i = 0
    · subst i
      exact (ht.initial_entry t.bp (i := 3) (by decide)).trans d.zero
    exact ht.initial_gap t.coprime h (by omega)
  have hu : F.coeff 9 = a^2*L.eval 0 := by
    rw [show F = _ from rfl,ht.initial_top t.bp,d.top,face,stem,ho.split,
      mul_left_comm (C _),← mul_assoc,← pow_add,show 5+4 = (9:ℕ) by decide,
      ← zero_add 9,coeff_X_pow_mul,coeff_zero_eq_eval_zero,eval_mul,eval_C,expand_eval]
    simp
  have hL : (initialCol (lower P) 1 3 12).leadingCoeff = (a^2*L.eval 0)^3 := by
    have hd : (initialCol (lower P) 1 3 12).natDegree = 12 := c.first.column_degree t.ap t.bp t.first
    rw [← coeff_natDegree,hd,t.first.initial_top t.bp,leading ho s.first]
  have hw : initialCol (product b (lower P)) 1 3 (3*9) = X^15*initialCol (lower P) 1 3 12 := by
    change initialCol ((weight b)^3*lower P) 1 3 (3*5+3*4) = _
    rw [(((weighted_bound b).inward_power 3).initial_mul t.first).2,
      (weighted_bound b).initial_power,weight_initial,← pow_mul]
  have hh (i : ℕ) (hi : 3 < i) : (initialCol (lower P) 1 3 12).coeff i = (F^3).coeff (i+15) := by
    have hv := hb.initial_equal (ht.inward_power 3) ⟨W,d.eqn⟩ (i := i+15) (by omega)
    rw [hw,coeff_X_pow_mul,ht.initial_power] at hv
    exact hv
  refine read_cube hF hu (mul_ne_zero (pow_ne_zero _ s.sep) ho.nz) hL (hh 9 (by decide))
    (hh 6 (by decide)) ?_
  have hd' := (ht.inward_power 3).initial_entry t.bp (i := 3) (j := 3+15) (by decide)
  have hd := hb.initial_entry t.bp (i := 3) (j := 3+15) (by decide)
  rw [hw,coeff_X_pow_mul] at hd
  rw [ht.initial_power] at hd'
  rw [hd,show F = _ from rfl,hd',← entry_sub,d.eqn,entry_row]

end J2.FivePairs
