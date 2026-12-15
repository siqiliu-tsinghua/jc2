module

public import J2.Discriminant.Bounds
public import J2.Residue.Descend

/-! # Support at the three surviving positive slopes -/

@[expose] public section
noncomputable section
namespace J2.Eighteen
open Residue Cluster MvPolynomial TwoRoots

variable {K : Type*} [Field K] {P Q H U V F G : Plane K} {r p i e k : ℕ} {z : K}

/-- The three slopes are (4r+1)/(3r+1) with r = 0, 1, 4.
The distance from the supporting line at slope 4/3 is p per unit. -/
def Allowed (r p : ℕ) : Prop := (r = 0 ∧ p = 1) ∨ (r = 1 ∧ p = 3) ∨ (r = 4 ∧ p = 1)

structure Sector (r p e : ℕ) (P : Plane K) : Prop where
  allowed : Allowed r p
  side : Bound (inward (↑(4*r+1:ℕ)) (↑(3*r+1:ℕ))) P (-((↑(4*r+1:ℕ):ℤ)*↑(e*18:ℕ)))
  deep : Bound (inward 4 3) P (-(((72:ℤ)-p)*e))
  joint : entry P ((4*r+1)*p*e) (e*(18-(3*r+1)*p)) ≠ 0

theorem sector (hr : Allowed r p)
    (hs : Bound (inward (↑(4*r+1:ℕ)) (↑(3*r+1:ℕ))) P (-((↑(4*r+1:ℕ):ℤ)*↑(e*18:ℕ))))
    (hu : Starts (focus (4*r+1) (3*r+1) (e*18) P) (e*(18-(3*r+1)*p)))
    (hb : Bound (inward 1 3) (focus (4*r+1) (3*r+1) (e*18) P) (-↑(e*(18-(3*r+1)*p):ℕ))) :
    Sector r p e P := by
  refine ⟨hr,hs,?_,?_⟩
  · intro m hm
    obtain ⟨v,hv⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr (hs m hm))
    have hn := hs m hm
    rw [wt_inward] at hn hv
    have he : entry (focus (4*r+1) (3*r+1) (e*18) P) v (m 1) = entry P (m 0) (m 1) := by
      apply hs.dir_entry (by omega)
      rcases hr with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
    have ht := hb _ (mem_support_iff.mpr (he.trans_ne
      (by rw [entry,idx_eta];exact mem_support_iff.mp hm)))
    rw [wt_inward,idx_left,idx_right] at ht
    rw [wt_inward]
    rcases hr with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  have he : entry (focus (4*r+1) (3*r+1) (e*18) P) 0 (e*(18-(3*r+1)*p)) =
      entry P ((4*r+1)*p*e) (e*(18-(3*r+1)*p)) := by
    apply hs.dir_entry (by omega)
    rcases hr with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  exact he.symm.trans_ne (mem_support_iff.mp hu.mem)

theorem Sector.shift (h : Sector r p e P) (z : K) (hi : 1 < i) :
    Sector r p e (subst (x K) (shiftY i z) P) := by
  have hr := h.allowed
  have hx := bound_x K (inward (↑(4*r+1:ℕ)) (↑(3*r+1:ℕ)))
  have hl : (i:ℤ)*inward (↑(4*r+1:ℕ)) (↑(3*r+1:ℕ)) 0 <
      inward (↑(4*r+1:ℕ)) (↑(3*r+1:ℕ)) 1 := by
    rw [inward_zero,inward_one]
    rcases hr with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  have hy := bound_shiftY hl.le z
  refine ⟨hr,h.side.subst hx hy,h.deep.subst (bound_x _ _)
    (bound_shiftY (by rw [inward_zero,inward_one];omega) z),?_⟩
  have ht : wt (inward (↑(4*r+1:ℕ)) (↑(3*r+1:ℕ))) (idx ((4*r+1)*p*e) (e*(18-(3*r+1)*p))) =
      -((↑(4*r+1:ℕ):ℤ)*↑(e*18:ℕ)) := by
    rw [wt_inward,idx_left,idx_right]
    rcases hr with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  have hf : face (inward (↑(4*r+1:ℕ)) (↑(3*r+1:ℕ)))
      (inward (↑(4*r+1:ℕ)) (↑(3*r+1:ℕ)) 1) (shiftY i z) = y K := by
    rw [shiftY,map_add,(isWeightedHomogeneous_X K _ 1).weightedHomogeneousComponent_same,
      ((hx.pow i).C_mul z).face_zero hl,add_zero]
  rw [← entry_face ht,h.side.face_subst hx hy,hf,
    (isWeightedHomogeneous_X K _ 0).weightedHomogeneousComponent_same,subst_id,entry_face ht]
  exact h.joint

end J2.Eighteen
