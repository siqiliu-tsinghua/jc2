module

public import J2.Fifteen378.Angles

/-! # Two moments force equal residues at three quintuple positions

The two moments imply that each residue times the derivative of the
cubic of positions is the same. Its fifth power is a fixed nonzero
multiple of the residue by the terminal equation.
-/

@[expose] public section
noncomputable section
namespace J2.Fifteen378
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {f : K[X]}
    {J z t a b : K}

open scoped Classical

private theorem equal_residues (hJ : J ≠ 0) (h : 4*a^4*z^5 = J)
    (h' : 4*b^4*t^5 = J) (he : a*z = b*t) : a = b := by
  apply mul_left_cancel₀ hJ
  calc
    J*a = 4*(a*z)^5 := by rw [← h]; ring
    _ = 4*(b*t)^5 := by rw [he]
    _ = J*b := by rw [← h']; ring

variable [CharZero K] [IsAlgClosed K]

theorem unbalanced (hm : f.Monic) (hd : f.natDegree = 15) (hJ : J ≠ 0)
    (hex : ∃ z, f.rootMultiplicity z = 5) (W : K → K)
    (h₀ : ∑ z ∈ group f 5, W z = 0)
    (h₁ : ∑ z ∈ group f 5, z*W z = 0)
    (h : ∀ z ∈ group f 5, 4*(W z)^4*amplitude f 5 z = J) : False := by
  obtain ⟨M,hM,hf,_⟩ := group_factor hm (by decide : 0 < 5)
  rw [hf,((nodes_monic _).pow _).natDegree_mul hM,natDegree_pow,nodes_degree] at hd
  have hp : 0 < (group f 5).card := by
    obtain ⟨z,hz⟩ := hex
    exact Finset.card_pos.mpr ⟨z,(mem_group (by decide)).mpr hz⟩
  have hn (z : K) (hz : z ∈ group f 5) : W z ≠ 0 := by
    intro e
    exact hJ (by rw [← h z hz,e]; ring)
  rcases (show (group f 5).card = 1 ∨ (group f 5).card = 2 ∨ (group f 5).card = 3 by omega)
    with h₁'|h₂|h₃
  · obtain ⟨z,he⟩ := Finset.card_eq_one.mp h₁'
    rw [he,Finset.sum_singleton] at h₀
    exact hn z (by simp [he]) h₀
  · obtain ⟨z,t,hzt,he⟩ := Finset.card_eq_two.mp h₂
    rw [he,Finset.sum_insert (by simp [hzt]),Finset.sum_singleton] at h₀ h₁
    exact mul_ne_zero (sub_ne_zero.mpr hzt) (hn z (by simp [he]))
      (by linear_combination h₁-t*h₀)
  obtain ⟨a,b,c,hab,hac,hbc,he⟩ := Finset.card_eq_three.mp h₃
  have hm' : M = 1 := by
    have hd' : M.natDegree = 0 := by omega
    rw [eq_C_of_natDegree_eq_zero hd',← hd',hM.coeff_natDegree,map_one]
  have hN : nodes (group f 5) = (X-C a)*((X-C b)*(X-C c)) := by
    rw [nodes,he,Finset.prod_insert (by simp [hab,hac]),Finset.prod_insert (by simp [hbc]),
      Finset.prod_singleton]
  have hw (z : K) (hz : z ∈ group f 5) := h z hz
  have ht (z : K) (hz : z ∈ group f 5) :
      4*W z^4*((derivative ((X-C a)*((X-C b)*(X-C c)))).eval z)^5 = J := by
    have hh := hw z hz
    rwa [nodes_amplitude hz hf,hN,hm',eval_one,mul_one] at hh
  have ha := ht a (by simp [he])
  have hb := ht b (by simp [he])
  have hc := ht c (by simp [he])
  simp [derivative_mul] at ha hb hc
  rw [he,Finset.sum_insert (by simp [hab,hac]),Finset.sum_insert (by simp [hbc]),
    Finset.sum_singleton] at h₀ h₁
  have h₂ := equal_residues hJ ha hb (by linear_combination (a-b)*h₁-c*(a-b)*h₀)
  have h₃ := equal_residues hJ ha hc (by linear_combination (a-c)*h₁-b*(a-c)*h₀)
  rw [← h₂,← h₃] at h₀
  exact mul_ne_zero (by norm_num : (3:K) ≠ 0) (hn a (by simp [he]))
    (by linear_combination h₀)

end J2.Fifteen378
