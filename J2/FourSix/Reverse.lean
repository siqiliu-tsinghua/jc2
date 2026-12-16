module

public import J2.Path.Witness
public import J2.IntegralAxis.Lower

/-! # The opposite singleton gives a nonzero term at the end of the degree-five edge -/

@[expose] public section
noncomputable section
namespace J2.FourSix
open MvPolynomial Opposite

variable {K : Type*} [Field K] {P Q H : Plane K} {z a : K}

set_option maxHeartbeats 800000 in
theorem reverse_marks : marks 78 26 26 1 = [⟨1,2,26,0,[26]⟩] := by decide +kernel

theorem reverse (h : Routed P Q H z 2 3 78 26 78 26 13 4 26 9 6 ⟨78,26,[]⟩) :
    ∃ c : K, Bound (reverseDir 1 2) (shift c P) 52 ∧ idx 52 0 ∈ (shift c P).support := by
  obtain ⟨F,c,G,p,j,w,e,_,hm⟩ := h.reverse
  change _ ∈ marks 78 26 26 1 at hm
  rw [reverse_marks,List.mem_singleton,Label.mk.injEq] at hm
  obtain ⟨rfl,rfl,rfl,h₀,_⟩ := hm
  obtain ⟨α,_,ha,_,hp,_⟩ := e.powers
  have hn : (row F).eval 0 ≠ 0 := by
    intro hz
    have := (Polynomial.rootMultiplicity_pos e.ne).mpr hz
    omega
  have ht := congrArg col hp
  rw [map_mul,col_C,map_pow,col_flip] at ht
  have hc : (col (face (reverseDir 1 2) (↑(2*26:ℕ)) (shift c P))).coeff 0 ≠ 0 := by
    rw [ht,Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_pow]
    exact mul_ne_zero ha (pow_ne_zero _ hn)
  obtain ⟨i,hi,hy⟩ := profile_hit (i := 1) hc
  obtain ⟨hi,he⟩ := mem_face_iff.mp hi
  rw [reverseDir,wt_dir] at he
  have : i = idx 52 0 := exp_ext (by rw [idx_left]; omega) (by rw [idx_right,hy])
  exact ⟨c,e.first.bound,this ▸ hi⟩

theorem span (hp : Bound (mixed 13 4) P 52) (hq : Bound (reverseDir 1 2) P 52)
    (ha : a ≠ 0) (ht : idx 52 0 ∈ P.support) :
    Level (dir 1 5) (C a*reindex (mixed 13 4) 52 1 P) 52 ∧
    idx 260 0 ∈ (C a*reindex (mixed 13 4) 52 1 P).support := by
  constructor
  · apply Bound.C_mul
    intro m hm
    obtain ⟨i,hi,rfl⟩ := reindex_hit hm
    have hu := hq _ hi
    rw [reverseDir,wt_dir] at hu
    rw [wt_dir,dir_one,idx_left,idx_right,Int.toNat_of_nonneg (sub_nonneg.mpr (hp _ hi)),wt_mixed]
    omega
  apply mem_support_iff.mpr
  change entry _ 260 0 ≠ 0
  rw [entry_scale]
  have he := Cover.mixed_entry (u := 13) (v := 4) (E := 52) hp (by decide) ht
  rw [wt_mixed,idx_left,idx_right] at he
  exact mul_ne_zero ha (he.trans_ne (mem_support_iff.mp ht))

end J2.FourSix
