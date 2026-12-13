module

public import J2.Eleven.Frame
public import J2.Transfer.Swap

/-! # A common angular coordinate with bounded transverse degree -/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.Eleven
open Good

variable {K : Type*} [Field K] {f g l : Polynomial K} {P Q R W : Plane K} {J β : K} {n γ i j : ℕ}
open Moment Residue Light

theorem Regular.shift [CharZero K] (h : Regular P Q) (hp : Frame 3 P) :
    ∃ u : Polynomial K, u.eval 0 = 0 ∧
      Bound (axis 0) (translateY u (angular 3 P)) (↑(3:ℕ)) := by
  rcases h.origin with ⟨hl,_⟩ | ⟨s,a,p,hs,ha,he,hp',hl,_,hb,_⟩
  · refine ⟨0,by simp,?_⟩
    rw [translateY,map_zero,add_zero,subst_id]
    intro d hd
    obtain ⟨v,hv,rfl⟩ := angular_hit hp hd
    have ht := hl v hv
    rw [wt_dir,dir_one] at ht
    rw [wt_axis,idx_left]
    omega
  obtain ⟨q,hq,ht⟩ := invert_arc p a
  have hh := dual_dvd hs ha h.first hl (by omega) hb ht (hq.trans_ne hp')
  rw [he] at hh
  obtain ⟨q',hq',hd⟩ := truncate_shift (by decide) hh
  exact Bound.swap (d := 4) hp.bound hq' hd

end J2.Eleven
