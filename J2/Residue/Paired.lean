module

public import J2.Residue.Mirror
public import J2.Residue.Shifts
public import J2.Cluster.Focus

/-! # Pairs of centers on faces of even denominator -/

@[expose] public section
noncomputable section
namespace J2.Residue
open MvPolynomial Cluster

variable {K : Type*} [Field K] {P Q : Plane K} {a b m N i : ℕ} {v w z : K}

/-- On any reduced slope with even denominator the simultaneous reflection
fixes an even-height face. -/
theorem mirror_even (h : Bound (inward a b) P (-((a:ℤ)*m)))
    (ha : Odd a) (hb : Even b) (hm : Even m) :
    mirror (focus a b m P) = focus a b m P := by
  have hh : mirror (zoom a b P) = zoom a b P := by
    simp [mirror,zoom,subst_subst,hb.neg_pow,ha.neg_pow]
  unfold focus
  rw [← Nat.cast_mul] at h ⊢
  rw [zoom_eq h,map_mul,map_pow,show mirror (x K) = -x K from subst_x _ _,
    (hm.mul_left a).neg_pow] at hh
  exact mul_left_cancel₀ (pow_ne_zero _ (X_ne_zero 0 : x K ≠ 0)) hh

theorem mirror_center (P : Plane K) (z : K) :
    mirror (center z P) = center (-z) (mirror P) := by
  simp [mirror,center,subst_subst,add_comm]

/-- The odd-order residues at opposite centers agree even when other
orbits contribute at the same order. -/
theorem Value.paired (h : Value (center z P) (center z Q) m N i v)
    (g : Value (center (-z) P) (center (-z) Q) m N i w)
    (hp : mirror P = P) (hq : mirror Q = Q)
    (hm : 0 < m) (hn : Even N) (hi : i < N) (ht : Odd i) : v = w := by
  obtain ⟨B,R,h,hB,rfl⟩ := h
  obtain ⟨D,S,g,hD,rfl⟩ := g
  have h' := h.reflect hn
  rw [mirror_center,mirror_center,hp,hq] at h'
  have he : border (reflect m B) = border D := by
    rw [reflect,map_mul,border_C,mirror_border,hB,hD,Polynomial.pow_comp,
      Polynomial.X_comp,map_pow,map_neg,map_one,← mul_pow,neg_mul_neg,one_mul]
  have hx := x_dvd_entry (h'.unique g he) hi (m-1)
  have hv : Even (m+(i+(m-1))) := by
    obtain ⟨n,rfl⟩ := ht
    exact ⟨m+n,by omega⟩
  rwa [entry_sub,reflect_entry,hv.neg_one_pow,one_mul,sub_eq_zero] at hx

end J2.Residue
