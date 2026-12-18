module

public import J2.Twenty345.Spot
public import J2.Twenty345.Extremal

/-! # The two local contributions to the scaled Hankel matrix -/

@[expose] public section
noncomputable section
namespace J2.Twenty345
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

open Poles Minors Residue Hankel
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f A : K[X]} {T : ℕ → Plane K}
    {s : Finset K} {m : K → ℕ} {u c : K}
    {z v : K} {G W : Plane K} {i j : ℕ} {α a : K → K}

def moment (s : Finset K) (w : K → K) (j : ℕ) := ∑ z ∈ s, z^j*w z

def curved (f : K[X]) (a : K → K) (z : K) :=
  ((derivative (nodes (group f 3))).eval z)^2*second f a z

namespace Input
variable (h : Input P Q R f J)
include h

theorem read (hr : Read P (G*Q) P 40 128 A) (hi : i ≤ 9) (w : K → K)
    (hw : ∀ z ∈ group f 3, ∀ r,
      Value (center z P) (center z (G*Q)) 6 128 i r → r = w z) :
    A.coeff i = ∑ z ∈ group f 3, w z := by
  obtain ⟨D,hd,rfl⟩ := hr
  rw [slice_coeff]
  have ht : AtIndex P (G*Q) (2*20) 128 i (entry D i (40-1)) := ⟨_,_,hd,rfl⟩
  obtain ⟨u,hu,hv⟩ := ht.root_sum (c := 1) (by rw [map_one,one_mul,h.first])
    one_ne_zero h.monic h.degree (by decide) (by decide) (by omega)
  rw [← hu]
  symm
  refine (Finset.sum_congr rfl (g := u) ?_).trans (Finset.sum_subset (Finset.filter_subset _ _) ?_)
  · intro z hz
    have ho := (mem_group (by decide : 0 < 3)).mp hz
    have hs := hv z ((rootMultiplicity_pos h.monic.ne_zero).mp (by omega))
    rw [ho] at hs
    exact (hw z hz _ hs).symm
  intro z hz hn
  have ho := (GD.root_mem h.monic.ne_zero).mp hz
  have hs := hv z ((rootMultiplicity_pos h.monic.ne_zero).mp ho)
  have hm : f.rootMultiplicity z ≠ 2 := by
    intro he
    have h₂ := (mem_group (by decide : 0 < 2)).mpr he
    rw [Finset.card_eq_zero.mp h.profile.2] at h₂
    exact Finset.notMem_empty _ h₂
  rw [mem_group (by decide : 0 < 3)] at hn
  have := h.upper z
  rw [map_mul] at hs
  exact MomentOrder.light (h.source.centered z).single (l := 2)
    (by omega) (by decide) (by omega) (by omega) (by omega) hs

variable (b : Spots P Q f J α a)
include b

theorem line_zero (he : G = lines α (group f 3)^j*W) (hj : j ≤ 2)
    (hr : Read P (G*Q) P 40 128 A) (hi : 2*i < 12+3*j) : A.coeff i = 0 := by
  rw [h.read hr (by omega) (fun _ => 0),Finset.sum_const_zero]
  intro z hz r hv
  apply (b z hz).early (j := j) (W := lines α ((group f 3).erase z)^j*W) _ hj hv hi
  rw [he,lines_split α hz,mul_pow,mul_assoc]

theorem base_row (hr : Read P (y K^j*Q) P 40 128 A) :
    A.coeff 6 = moment (group f 3) (first f a) j := by
  apply h.read hr (by decide)
  intro z hz r hv
  simpa only [map_pow,border_y,eval_pow,eval_X] using (b z hz).base hv

theorem next_row (he : G = lines α (group f 3)^2*y K^j) (hr : Read P (G*Q) P 40 128 A) :
    A.coeff 9 = moment (group f 3) (curved f a) j := by
  apply h.read hr (by decide)
  intro z hz r hv
  have hh := (b z hz).next (W := lines α ((group f 3).erase z)^2*y K^j)
    (by rw [he,lines_split α hz,mul_pow,mul_assoc]) hv
  rw [hh,map_mul,map_pow,lines_border,map_pow,border_y,eval_mul,eval_pow,eval_pow,eval_X,
    curved,nodes_derivative hz]
  ring

theorem initial (ht : Moments P Q T) : InitialMoments (group f 3) (first f a) 3 := by
  intro j hj
  have hr : Read P (y K^j*Q) P 40 128 (forward T 40 j) := ⟨_,(ht j).forward _,rfl⟩
  rw [← moment,← h.base_row b hr,h.lower_zero ht hj,coeff_zero]

end Input

end J2.Twenty345
