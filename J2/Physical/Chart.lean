module

public import J2.Transfer.Swap
public import J2.Approx.Rim
public import J2.Cluster.Focus

/-! # A polynomial chart for two reverse centres and a forward half slope -/

@[expose] public section
noncomputable section
namespace J2.Physical
open Polynomial Residue Cluster

variable {K : Type*} [Field K] {P Q R A B T U V W : Plane K}
    {f g : Polynomial K} {a b d z J : K} {m n r k i j : ℕ}

open MvPolynomial

/-- In the new variables u and Z the physical polynomial is multiplied by
u^r, and its ascending powers are the descending powers of the inverse. -/
def chart (m r : ℕ) (d : K) (P : Plane K) :=
  reindex (dir 1 2) (↑(2*m+r:ℕ)) 1 (J2.tilt d (Moment.turn m (2*m) P))

def square (d : K) := y K^2-MvPolynomial.C d*(x K*y K)

def plug (d : K) := subst (x K*y K) (square d)

structure Frame (m r : ℕ) (d : K) (P : Plane K) : Prop where
  rim : Rim m P d
  level : Level (dir 1 1) P (2*m)
  limit : r ≤ 2*m
  edge : Bound (inward 1 2) P (-(↑(2*m-r:ℕ):ℤ))

theorem tilt_index (h : Bound (dir 1 2) P (↑n)) (d : K) :
    reindex (dir 1 2) (↑n) 1 (J2.tilt d P) = J2.tilt d (reindex (dir 1 2) (↑n) 1 P) := by
  have hx (l : ℤ) : reindex (dir 1 2) l 1 (x K) = x K^(l-1).toNat := by
    simpa using reindex_xy (dir 1 2) l 1 0 (1:K)
  have hy : reindex (dir 1 2) (dir 1 2 1) 1 (y K) = y K := by
    simpa using reindex_xy (dir 1 2) (dir 1 2 1) 0 1 (1:K)
  have ht : reindex (dir 1 2) (dir 1 2 0) 1 (x K) = 1 := by rw [hx]; simp
  have hb : Bound (dir 1 2) (shiftY 1 d) (dir 1 2 1) := by
    rw [shiftY,pow_one]
    exact (bound_y _ _).add (((bound_x _ _).C_mul d).mono (by decide : dir 1 2 0 ≤ dir 1 2 1))
  have hu : reindex (dir 1 2) (dir 1 2 1) 1 (shiftY 1 d) = shiftY 1 d := by
    rw [shiftY,pow_one,map_add,hy,reindex_C_mul,hx]
    simp
  rw [J2.tilt,h.reindex_subst (bound_x _ _) hb ht,hu]

theorem plug_tilt (P : Plane K) (d : K) :
    plug d (J2.tilt d P) = subst (x K*y K) (y K^2) P := by
  rw [plug,J2.tilt,subst_subst,shiftY,pow_one,map_add,map_mul,subst_x,subst_y,subst_C,
    square,sub_add_cancel]

namespace Frame
variable (h : Frame m r d P)
include h

theorem box : Moment.Box P m (2*m) :=
  ⟨h.rim.width,h.level.axis_of_level (by decide)⟩

theorem upper : Bound (dir 1 2) (Moment.turn m (2*m) P) (↑(2*m+r:ℕ)) := by
  intro v hv
  obtain ⟨w,hw,rfl⟩ := Moment.turn_hit hv
  have he := h.edge w hw
  have hl := h.box.left w hw
  have hr := h.box.right w hw
  rw [wt_dir,idx_left,idx_right]
  rw [wt_inward] at he
  rw [wt_axis] at hl hr
  omega

theorem bounds : Moment.Box (chart m r d P) r m := by
  have hl := h.rim.reverse h.level
  have hu := (Moment.turn_bound m (2*m) P).right.tilt (by decide) d
  constructor <;> intro v hv <;> obtain ⟨w,hw,rfl⟩ := reindex_hit hv
  · have := hl w hw
    rw [wt_axis,idx_left,wt_dir]
    rw [wt_inward] at this
    omega
  · rw [wt_axis,idx_right]
    simpa only [wt_axis] using hu w hw

theorem relation : plug d (chart m r d P) = y K^r*focus 1 2 (2*m-r) P := by
  rw [chart,tilt_index h.upper,plug_tilt,P.as_sum,map_sum,map_sum,map_sum]
  unfold focus
  rw [map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  have h₀ := h.box.left e he
  have h₁ := h.box.right e he
  have h₂ := h.edge e he
  have h₃ := h.limit
  rw [wt_axis] at h₀ h₁
  rw [wt_inward] at h₂
  rw [Moment.turn_monomial,reindex_term,wt_dir,idx_left,idx_right,reindex_term,wt_inward,
    map_mul,map_mul,map_pow,map_pow,subst_C,subst_x,subst_y,mul_pow,← pow_mul,
    mul_assoc (x K^_),← pow_add,mul_left_comm (y K^r) (MvPolynomial.C _),
    mul_left_comm (y K^r) (x K^_),← pow_add]
  congr 3 <;> norm_num <;> omega

end Frame

end J2.Physical
