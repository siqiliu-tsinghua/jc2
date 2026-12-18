module

public import J2.Eight351.Phase
public import J2.TwoFiftyFive.Triple.Factors

/-! # Passing from signed nodes to a differential equation on three factors -/

@[expose] public section
noncomputable section
namespace J2.Eight351
open Polynomial
open scoped Classical

namespace Reduction
open ClockReduction IsLocalRing
open TwoFiftyFive.Triple (num num_sub num_sdiff)
variable {ι : Type*} {s t r : Finset ι} {m : ι → ℕ}
open TripleClock (label)
open TwoFiftyFive.Triple (weightProduct product_map product_outer product_affine)
variable {K : Type*} [Field K] {i : ι}
open TwoFiftyFive.Triple (part part_degree part_insert)
open Eightfold.Mother TripleClock

theorem factored (x : ι → K) (h : Each s m) :
    let f := part s x m
    sites s x = f 8*f 1*f 0 ∧ numerator s x (sign m) = clockOp (f 8) (f 1) (f 0) := by
  induction s using Finset.induction_on with
  | empty => simp [clockOp,numerator,part,fibre,sites]
  | @insert i s hi ih =>
    obtain ⟨he,hn⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    have hh := h i (Finset.mem_insert_self ..)
    dsimp only
    rw [sites_insert x hi,numerator_insert x _ hi,he,hn]
    rcases hh with hv|hv|hv <;>
      norm_num [part_insert hi,hv,sign,clockOp,derivative_mul,map_ofNat] <;> constructor <;> ring

theorem phase_at (h : Each s m) (x : ι → K) (hi : i ∈ s) (hm : m i = 8) :
    phase s x m i = ((derivative (part s x m 8)).eval (x i))^3 *
      (part s x m 1).eval (x i)^2 := by
  have hp (k : ℕ) : ∏ j ∈ fibre (s.erase i) m k, (x i-x j)^exponent (m j) =
      (part (s.erase i) x m k).eval (x i) ^ exponent k := by
    rw [part,sites,eval_prod,← Finset.prod_pow]
    refine Finset.prod_congr rfl (fun j hj => ?_)
    rw [eval_sub,eval_X,eval_C,(mem_fibre.mp hj).2]
  have he : phase s x m i = ∏ k ∈ {0,1,8},
      (part (s.erase i) x m k).eval (x i) ^ exponent k := by
    have hu := Finset.prod_fiberwise_of_maps_to (s := s.erase i) (t := {0,1,8})
      (g := m) (fun j hj => by simpa using h j (Finset.mem_of_mem_erase hj))
        (fun j => (x i-x j)^exponent (m j))
    refine hu.symm.trans (Finset.prod_congr rfl (fun k _ => ?_))
    rw [← hp]
    congr 1
    ext j
    rw [Finset.mem_filter,mem_fibre]
  have hr (k : ℕ) : fibre (s.erase i) m k = (fibre s m k).erase i := by
    ext j
    simp only [mem_fibre,Finset.mem_erase]
    tauto
  have hd : (derivative (part s x m 8)).eval (x i) =
      (part (s.erase i) x m 8).eval (x i) := by
    rw [part,part,hr,sites_derivative x (mem_fibre.mpr ⟨hi,hm⟩),sites_gap]
  have h₀ (k : ℕ) (hk : k ≠ 8) : part (s.erase i) x m k = part s x m k := by
    rw [part,hr,Finset.erase_eq_of_notMem (by simp [mem_fibre,hm,hk.symm])]
    rfl
  rw [he,hd]
  norm_num [exponent,h₀ 1 (by decide)]
  ring

end Reduction

end J2.Eight351
