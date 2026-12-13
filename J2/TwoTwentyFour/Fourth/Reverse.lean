module

public import J2.TwoTwentyFour.Fourth.Input
public import J2.Cover.Flip
public import J2.Poles.Reverse
public import J2.Local.Unpad
public import J2.Coefficients.Shift

/-! # Simultaneous reversal at the two terminal directions -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyFour.Fourth
open MvPolynomial Cover Residue

variable {K : Type*} [Field K] {P Q : Plane K} {e : ℕ} {a b c d t w l J : K}

def turn (e : ℕ) (P : Plane K) := reindex (dir 1 1) (↑(e*8:ℕ)) 1 P
def outer (e : ℕ) (P : Plane K) := flip 3 (2*e) (turn e P)
def inner (e : ℕ) (P : Plane K) := flip 4 (2*e) (turn e P)

namespace Side
variable (h : Side P e a b c d w l)
include h

theorem diag : Bound (dir 1 1) P (↑(e*8:ℕ)) := by
  rw [show dir 1 1 = ordinary by funext i; simp [dir,ordinary]]
  exact h.deg

theorem cap : Bound (flipDir 4) (turn e P) (↑(2*e:ℕ)) := by
  intro m hm
  have hh := h.diag.reverse_slope h.hill m hm
  rw [wt_dir] at hh
  rw [flipDir,wt_mixed]
  omega

theorem strip : Bound (flipDir 3) (turn e P) (↑(2*e:ℕ)) := by
  intro m hm
  have hh := h.cap m hm
  rw [flipDir,wt_mixed] at hh ⊢
  omega

theorem small : Bound (dir 7 (-3)) (turn e P) e := by
  intro m hm
  have hh := h.diag.reverse_slope h.low m hm
  rw [wt_dir] at hh ⊢
  omega

theorem total : Bound (dir 1 1) (turn e P) (↑(e*8:ℕ)) := by
  intro m hm
  obtain ⟨n,hn,rfl⟩ := reindex_hit hm
  rw [wt_dir,idx_left,idx_right,Int.toNat_of_nonneg (sub_nonneg.mpr (h.diag _ hn)),wt_dir]
  omega

theorem horizontal : Bound (axis 1) (outer e P) (↑(2*e:ℕ)) := by
  intro m hm
  obtain ⟨n,hn,rfl⟩ := reindex_hit hm
  have ht := h.total n hn
  have hh := h.cap n hn
  rw [wt_dir] at ht
  rw [flipDir,wt_mixed] at hh
  rw [wt_axis,idx_right]
  omega

theorem deep : Bound (inward 2 3) (outer e P) (-(↑(5*e:ℕ):ℤ)) := by
  intro m hm
  obtain ⟨n,hn,rfl⟩ := reindex_hit hm
  have ht := h.small _ hn
  rw [wt_dir] at ht
  rw [wt_inward,idx_left,idx_right,Int.toNat_of_nonneg (sub_nonneg.mpr (h.strip _ hn)),
    flipDir,wt_mixed]
  omega

theorem edge : entry (outer e P) (2*e) (2*e) ≠ 0 := by
  rw [outer,entry_flip h.strip (j := e*6) (by omega),turn,h.diag.reindex_entry (i := 0) (by omega)]
  exact mem_support_iff.mp h.root.mem

end Side

theorem Input.outer_jac [CharZero K] (h : Input P Q a b c d w l J) :
    localJac 8 14 (outer 4 P) (outer 7 Q) = C J*(x K^17*y K) := by
  have he := reverse_source h.left.diag h.right.diag h.eqn (j := 1) (by decide)
  change jac (turn 4 P) (turn 7 Q) = _ at he
  have ht := reindex_mixed (u := -1) (v := -3) h.left.strip h.right.strip
  rw [he,show -(((-1:ℤ):Plane K))*y K*(C J*x K^1) = monomial (idx 1 1) J by
    rw [monomial_pair,idx_left,idx_right]; simp; ring,reindex_term,wt_mixed,idx_left,idx_right]
    at ht
  simpa [outer,Cover.flip,flipDir] using ht

namespace Side
variable (h : Side P e a b c d w l)
include h

theorem link : subst (x K) (x K*y K) (inner e P) = outer e P := by
  unfold inner outer Cover.flip
  rw [(turn e P).as_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have h₄ := h.cap _ hm
  have h₃ := h.strip _ hm
  rw [reindex_term,map_mul,subst_C,map_mul,map_pow,subst_x,map_pow,subst_y,
    mul_pow,← mul_assoc (x K ^ _),← pow_add,reindex_term]
  simp only [flipDir,wt_mixed] at h₄ h₃ ⊢
  congr 3
  omega

theorem expand : x K^(30*e)*subst (x K*y K) (y K^4) (inner e P) =
    y K^(2*e)*zoom 5 4 P := by
  unfold inner Cover.flip turn zoom
  rw [P.as_sum,map_sum,map_sum,map_sum,map_sum,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  have hh := h.hill _ hm
  have ht := h.diag _ hm
  rw [wt_inward] at hh
  rw [wt_dir] at ht
  rw [reindex_monomial,reindex_term,flipDir,wt_mixed,idx_left,idx_right,wt_dir,monomial_pair]
  let i := (↑(e*8:ℕ) - ((m 0:ℤ)*1+m 1*1)).toNat
  simp only [map_mul,map_pow,subst_C,subst_x,subst_y,mul_pow,← pow_mul]
  have hx : 30*e+((↑(2*e:ℕ):ℤ)-(-1*(m 1:ℤ)- -(↑(4:ℕ):ℤ)*i)).toNat =
      4*m 0+5*m 1 := by unfold i; omega
  have hy : ((↑(2*e:ℕ):ℤ)-(-1*(m 1:ℤ)- -(↑(4:ℕ):ℤ)*i)).toNat+4*i = 2*e+m 1 := by unfold i; omega
  generalize hi : (↑(e*8:ℕ) - ((m 0:ℤ)*1+m 1*1)).toNat = u
  unfold i at hx hy
  rw [hi] at hx hy
  generalize hj : ((↑(2*e:ℕ):ℤ)-(-1*(m 1:ℤ)- -(↑(4:ℕ):ℤ)*u)).toNat = v at *
  have h₁ := congrArg ((x K)^·) hx
  have h₂ := congrArg ((y K)^·) hy
  rw [pow_add,pow_add] at h₁ h₂
  linear_combination C (P.coeff m)*(y K^v*y K^(4*u))*h₁ + C (P.coeff m)*(x K^(4*m 0)*x K^(5*m 1))*h₂

end Side

end J2.TwoTwentyFour.Fourth
