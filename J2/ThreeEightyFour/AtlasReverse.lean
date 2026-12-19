module

public import J2.ThreeEightyFour.Table
public import J2.TwentyEightEnd.Input

/-! # The unique reverse shift of the thirty-twofold orbit -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open MvPolynomial Opposite

variable {K : Type*} [Field K]
    {P Q H : Plane K} {z a : K} {u v c k : ℕ}

set_option maxHeartbeats 3600000 in
theorem reverse_marks : marks 96 32 32 1 = [⟨1,2,32,0,[32]⟩] := by decide +kernel

theorem reverse (h : Routed P Q H z 2 3 96 32 96 32 u v 32 c k ⟨96,32,[]⟩) :
    ∃ c : K, Bound (reverseDir 1 2) (shift c P) 64 ∧ idx 64 0 ∈ (shift c P).support := by
  obtain ⟨F,c,G,p,j,w,e,_,hm⟩ := h.reverse
  change _ ∈ marks 96 32 32 1 at hm
  rw [reverse_marks,List.mem_singleton,Label.mk.injEq] at hm
  obtain ⟨rfl,rfl,rfl,h₀,_⟩ := hm
  obtain ⟨α,_,ha,_,hp,_⟩ := e.powers
  have hn : (row F).eval 0 ≠ 0 := by
    intro hz
    have := (Polynomial.rootMultiplicity_pos e.ne).mpr hz
    omega
  have ht := congrArg col hp
  rw [map_mul,col_C,map_pow,col_flip] at ht
  have hc : (col (face (reverseDir 1 2) (↑(2*32:ℕ)) (shift c P))).coeff 0 ≠ 0 := by
    rw [ht,Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_pow]
    exact mul_ne_zero ha (pow_ne_zero _ hn)
  obtain ⟨i,hi,hy⟩ := profile_hit (i := 1) hc
  obtain ⟨hi,he⟩ := mem_face_iff.mp hi
  rw [reverseDir,wt_dir] at he
  have : i = idx 64 0 := exp_ext (by rw [idx_left]; omega) (by rw [idx_right,hy])
  exact ⟨c,e.first.bound,this ▸ hi⟩

theorem span (hv : v = 1 ∨ v = 2) (hu : u = 3*v+1)
    (hp : Bound (mixed u v) P 64) (hq : Bound (reverseDir 1 2) P 64)
    (ha : a ≠ 0) (ht : idx 64 0 ∈ P.support) :
    Level (dir 1 (↑(v+1:ℕ))) (C a*reindex (mixed u v) 64 1 P) 64 ∧
    idx (64*(v+1)) 0 ∈ (C a*reindex (mixed u v) 64 1 P).support := by
  constructor
  · apply Bound.C_mul
    intro m hm
    obtain ⟨i,hi,rfl⟩ := reindex_hit hm
    have hb := hq _ hi
    rw [reverseDir,wt_dir] at hb
    rw [wt_dir,dir_one,idx_left,idx_right,Int.toNat_of_nonneg (sub_nonneg.mpr (hp _ hi)),wt_mixed]
    subst u
    rcases hv with rfl|rfl <;> norm_num at * <;> omega
  apply mem_support_iff.mpr
  change entry _ (64*(v+1)) 0 ≠ 0
  rw [entry_scale]
  have he := Cover.mixed_entry (u := u) (v := v) (E := 64) hp (by omega) ht
  rw [wt_mixed,idx_left,idx_right] at he
  rcases hv with rfl|rfl <;> exact mul_ne_zero ha (he.trans_ne (mem_support_iff.mp ht))

end J2.ThreeEightyFour.Atlas
