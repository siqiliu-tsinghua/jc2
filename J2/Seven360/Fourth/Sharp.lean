module

public import J2.Seven360.Fourth.Position
public import J2.MomentOrder.Sharp

/-! # The first moment at a slope greater than one -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

namespace Fourth

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W Z : Plane K} {z a J r ε : K} {f M A B D E : K[X]}
    {b i j k l m n d : ℕ} {s : Finset K}

variable {w : K} {L' : ℕ → K[X]}

variable {α β u v c e : K}

open MomentOrder Moment

set_option maxHeartbeats 550000 in
theorem half_place {E F : ℕ} {c : ℤ}
    (h : Fraction P (y K^1*Q) 48 A R) (hb : Below P Q 48 1)
    (hp : Bound (axis 1) P 48) (ht : (slice P 48).eval 0 ≠ 0)
    (hr : entry R i 47 ≠ 0) (hj : Source P Q E F c) (hc : c*48 ≤ E)
    (he : 0 < E) (hh : ((E:ℤ)+i-F)*24 = E)
    (hd : (border P).natDegree = 48) (hn : ∀ z, (border P).rootMultiplicity z ≠ 48) :
    ∃ z : K, z ≠ 0 ∧ (border P).rootMultiplicity z = 24 := by
  have hm : 0 < 48 := by decide
  have hf : border P ≠ 0 := fun h₀ => by simp [h₀] at hd
  have hs := ratio_of_source hj
  have hpos : 0 < (E:ℤ)+i-F := by omega
  obtain ⟨v,k,q,hk,hkm,hv,hq,hp',hw⟩ := coefficient_place h hb hp hm ht hr hj hc
  have hm' : k = 24 := by
    have hl := hn v
    have hu := mul_lt_mul_of_pos_left (show (k:ℤ) < 48 by omega) hpos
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
  have hle : l ≤ 24 := by
    by_cases hz : z = v
    · rw [hz,hv] at h₂; omega
    have := Cover.two_orders hf hz
    omega
  have hlow := Ratio.weight hu hl hb' hN hV ((hs.multiply _).centered z)
    (less_count hc hlm)
  have hhigh := mul_le_mul_of_nonneg_right (show (E:ℤ)+j-F ≤ (E:ℤ)+i-F by omega)
    (Int.natCast_nonneg l)
  have hl' : l = 24 := hle.antisymm (Int.ofNat_le.mp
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

set_option maxHeartbeats 600000 in
theorem half_direction {a b : ℤ} (h : Fraction P (y K^1*Q) 48 A R) (hb : Below P Q 48 1)
    (hp : Bound (axis 1) P 48) (ha : 0 < a) (hba : a < b)
    (hw : Bound (dir a b) P (48*b)) (hn : (slice P 48).coeff 0 ≠ 0)
    (hr : (slice R 47).coeff (A.natDegree+26) ≠ 0) (hj : Source P Q 48 72 4)
    (hd : (faceCol (dir a b) (48*b) P).natDegree = 48)
    (hn' : ∀ z, (faceCol (dir a b) (48*b) P).rootMultiplicity z ≠ 48) :
    ∃ z : K, z ≠ 0 ∧ (faceCol (dir a b) (48*b) P).rootMultiplicity z = 24 := by
  have hy := (bound_y K (dir a b)).pow 1
  have hv : Fraction P (y K^1*Q^1) 48 A R := by rwa [pow_one Q]
  obtain ⟨s,U,hF,hq,hR,h'⟩ := hv.dir_product_at (a*↑(72:ℕ)) (along_direction A ha) hw hy (by decide)
  rw [reindex_ypow,pow_one (reindex (dir a b) s 1 Q),Nat.cast_one,one_mul,one_mul,dir_one] at h'
  rw [Nat.cast_one,one_mul,one_mul,dir_one] at hR
  have hE : 0 ≤ 48*b-a*(↑(48:ℕ)) := by omega
  have h₁ := hj.dir_change (by decide) hw hq hE (sub_nonneg.mpr hF)
  have h₂ := hw.dir_top ha.ne' (by norm_num : (↑(0:ℕ):ℤ)*a+↑(48:ℕ)*b = 48*b) hn
  rw [slice_coeff] at hr
  have hle := hR _ (MvPolynomial.mem_support_iff.mpr hr)
  rw [wt_dir,idx_left,idx_right] at hle
  let u := (A.natDegree*a+(b+s)-↑(A.natDegree+26:ℕ)*a-47*b).toNat
  have hu : (u:ℤ) = A.natDegree*a+(b+s)-↑(A.natDegree+26:ℕ)*a-47*b :=
    Int.toNat_of_nonneg (by norm_num at hle ⊢; omega)
  have h₃ := hR.dir_entry (i := A.natDegree+26) (u := u) (j := 47) ha.ne'
    (by norm_num at hu ⊢; omega)
  have hb' : border (reindex (dir a b) (48*b) 1 P) = faceCol (dir a b) (48*b) P := hw.border_reindex _
  rw [← hb'] at hd hn' ⊢
  refine half_place h' (lower hb (by decide) ha.ne' hw hq) (reindex_y _ hp) h₂
    (h₃.trans_ne hr) h₁ ?_ ?_ ?_ hd hn'
  · rw [Int.toNat_of_nonneg hE]; norm_num; omega
  · omega
  rw [Int.toNat_of_nonneg hE,Int.toNat_of_nonneg (sub_nonneg.mpr hF),hu]
  push_cast
  ring

end Fourth

end J2.Seven360
