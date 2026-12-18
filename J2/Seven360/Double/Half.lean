module

public import J2.Seven360.Double.Sites
public import J2.MomentOrder.Infinity

/-! # Half-mass roots at equality -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

namespace Double

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W Z : Plane K} {z a J r ε : K} {f M A B D E : K[X]}
    {b i j k l m n d : ℕ} {s : Finset K}

variable {w : K} {L' : ℕ → K[X]}


open MomentOrder Moment

set_option maxHeartbeats 550000 in
theorem half_place {E F : ℕ} {c : ℤ}
    (h : Fraction P (y K^1*Q) 40 A R) (hb : Below P Q 40 1)
    (hp : Bound (axis 1) P 40) (ht : (slice P 40).eval 0 ≠ 0)
    (hr : entry R i 39 ≠ 0) (hj : Source P Q E F c) (hc : c*40 ≤ E)
    (he : 0 < E) (hh : ((E:ℤ)+i-F)*20 = E)
    (hd : (border P).natDegree = 40) (hn : ∀ z, (border P).rootMultiplicity z ≠ 40) :
    ∃ z : K, z ≠ 0 ∧ (border P).rootMultiplicity z = 20 := by
  have hm : 0 < 40 := by decide
  have hf : border P ≠ 0 := fun h₀ => by simp [h₀] at hd
  have hs := ratio_of_source hj
  have hpos : 0 < (E:ℤ)+i-F := by omega
  obtain ⟨v,k,q,hk,hkm,hv,hq,hp',hw⟩ := coefficient_place h hb hp hm ht hr hj hc
  have hm' : k = 20 := by
    have hl := hn v
    have hu := mul_lt_mul_of_pos_left (show (k:ℤ) < 40 by omega) hpos
    interval_cases q
    · norm_num at hp' hw
      have hx := le_of_mul_le_mul_left (hh.trans_le hw) hpos
      omega
    norm_num at hw
    omega
  rw [hm'] at hv
  by_cases hv' : v ≠ 0
  · exact ⟨v,hv',hv⟩
  obtain ⟨B,W,j,N,hg,hji,hN,hw⟩ := h.nonzero_piece hp hm ht hr E
  obtain ⟨z,l,U,V,hl,hlm,h₁,h₂,hu,hb',hV⟩ := hg.local_pole hm (by omega) hw
  have hle : l ≤ 20 := by
    by_cases hz : z = v
    · rw [hz,hv] at h₂; omega
    have := Cover.two_orders hf hz
    omega
  have hlow := Ratio.weight hu hl hb' hN hV ((hs.multiply _).centered z)
    (less_count hc hlm)
  have hhigh := mul_le_mul_of_nonneg_right (show (E:ℤ)+j-F ≤ (E:ℤ)+i-F by omega)
    (Int.natCast_nonneg l)
  have hl' : l = 20 := hle.antisymm (Int.ofNat_le.mp
    (le_of_mul_le_mul_left (hh.trans_le (hlow.trans hhigh)) hpos))
  by_cases hz : z ≠ 0
  · exact ⟨z,hz,h₂.trans hl'⟩
  have hi := initial hb hm hp ht hg (show j < N by omega)
  obtain ⟨a,ha⟩ := readings (hi.probes hg le_rfl) hm (by omega)
  have hz' := (GD.root_mem hg.monic.border_ne).mpr (show 0 < (border B).rootMultiplicity z by omega)
  have ht₀ := ha z hz' 0 (by decide)
  rw [h₁] at ht₀
  obtain ⟨D,S,hS,hD,_⟩ := ht₀
  have heq : center z (y K^1*Q) = y K^1*center z Q := by
    rw [center,map_mul,map_pow,subst_y,not_ne_iff.mp hz,map_zero,add_zero]
  rw [heq] at hu
  refine (hV (MomentOrder.centered hu hb' hl (hs.centered z) (less_count hc hlm) hN
    (by rw [hl']; norm_num; omega) ?_)).elim
  intro p hp'
  rw [show p = 0 by omega]
  refine ⟨S,replace_factor hS hu (hD.trans hb'.symm),fun t ht' => ?_⟩
  by_contra hne
  have ht'' := Ratio.weight hS hl hD (by omega : t+2*E < N) hne
    ((hs.centered z).multiply _) (less_count hc hlm)
  rw [hl'] at ht''
  omega

end Double

end J2.Seven360
