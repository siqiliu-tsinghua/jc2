module

public import J2.ThreeEightyNine.EightHorizontal

/-! # The rightmost vertex of the three-point polygon -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f : K[X]} {T : ℕ → Plane K} {p n : ℕ}

namespace Three

theorem vertex (g : Three P Q R T f J p n) {k : ℕ} (he : k+6*(p*n) = 66) :
    idx (6*n) k ∈ P.support := by
  have hx : 0 < dir p 1 0 := by simpa using g.split.pos
  have ht : Top (dir p 1) P 66 := top_of_mem (by simpa [Level] using g.split.level)
    g.toBoard.orders.2.vertex (by simp [wt_idx])
  have hf := ht.faceCol_ne hx.ne'
  have hz : (faceCol (dir p 1) 66 P).rootMultiplicity 0 = k :=
    Nat.add_right_cancel (g.split.order.trans he.symm)
  rw [row_order_zero] at hz
  obtain ⟨d,hd,hy⟩ := profile_hit (i:=1) (coeff_natTrailingDegree_ne_zero.mpr hf)
  obtain ⟨hm,hw⟩ := mem_face_iff.mp hd
  change d 1 = (faceCol (dir p 1) 66 P).natTrailingDegree at hy
  rw [hz] at hy
  rw [wt_dir,hy] at hw
  have hd' : d 0 = 6*n := by
    apply Nat.eq_of_mul_eq_mul_left g.split.pos
    rw [mul_left_comm p 6,mul_comm p (d 0)]
    norm_cast at hw
    omega
  rw [← hd',← hy,idx_eta]
  exact hm

theorem right_bound (g : Three P Q R T f J p n) : Bound (axis 0) Q ↑(9*n) := by
  let k := 66-6*(p*n)
  have he : k+6*(p*n) = 66 := by have := g.split.order; unfold k; omega
  have hm := g.vertex he
  obtain ⟨a,ha⟩ := top_exists (dir 200 1)
    (MvPolynomial.support_nonempty.mp (show P.support.Nonempty from ⟨_,hm⟩))
  have hb := ha.bound _ hm
  rw [wt_dir,idx_left,idx_right] at hb
  have hu : a ≤ 200*↑(6*n:ℕ)+66 := by
    obtain ⟨d,hm'⟩ := MvPolynomial.support_nonempty.mpr ha.2
    obtain ⟨hd,h⟩ := mem_face_iff.mp hm'
    have h₁ := g.horizontal _ hd
    have h₂ := g.table.monic.bound _ hd
    rw [wt_axis] at h₁ h₂
    rw [wt_dir] at h
    omega
  intro d hd
  obtain ⟨b,hb'⟩ := top_exists (dir 200 1)
    (MvPolynomial.support_nonempty.mp (show Q.support.Nonempty from ⟨_,hd⟩))
  have hh := g.toBoard.orders.1 (by decide) (by
    rw [dir_zero]; have := g.remaining; omega) ha hb'
  have hw := hb'.bound _ hd
  rw [wt_dir] at hw
  rw [dir_zero] at hh
  rw [wt_axis]
  omega

end Three

end J2.ThreeEightyNine.Eights
