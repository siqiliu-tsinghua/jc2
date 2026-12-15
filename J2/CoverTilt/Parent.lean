module

public import J2.CoverTilt.Row
public import J2.Poles.ParentSide

/-! # Recovering both edges from a nonzero child residue -/

@[expose] public section
noncomputable section
namespace J2.CoverTilt
open Polynomial Residue Moment Poles

variable {K : Type*} [Field K] {P Q : Plane K} {a z : K}
  {m n d e c γ k l N i j : ℕ} {A : Plane K → Plane K → Prop}

theorem child_row (hp : Bound (inward 1 1) P (-(k:ℤ)))
    (hl : Level (dir 1 1) P m) (hd : k+d = m) (a z : K) :
    Row 1 d k (child k a z P) (border P) := by
  have ho : Bound ordinary P m := by
    rw [show dir 1 1 = ordinary by funext i; simp [dir,ordinary]] at hl
    simpa [Level,ordinary] using hl
  have he : child k a 0 P = ramify 1 (child k a 0 P) := by
    simp [ramify,zoom,subst_id]
  have h₁ := row (by decide : 0 < 1) hp he ho (i := d) (by simpa using hd) z
  simpa only [child,center,map_zero,add_zero,subst_id,map_mul,subst_C] using h₁

/-- The integral descent also applies when the parent degrees and the
Jacobian defect have a common divisor. The child residue supplies
the equality needed to lower the parent. -/
theorem parent_rows [CharZero K] [IsAlgClosed K] (w : ParentColumn P Q m n k c γ)
    (g : Nested P Q k l A) (hs : Stable A)
    (ha : ∀ {U V}, A U V → AtIndex U V k N j 0 → False)
    (hi : m+i = n+1) (hj : j+l = i+(k-1)) (hd : k+d = m) (he : l+e = n) :
    ∃ U V : Plane K, A U V ∧ Row 1 d k U (border P) ∧ Row 1 e l V (border Q) := by
  obtain ⟨F,G,t,s,hF,hp,hq⟩ := w.lower_of_child g hs ha hi hj
  obtain ⟨a,b,z,_,h⟩ := s.realize
  rw [← hp,← hq]
  exact ⟨_,_,h,child_row s.left hF hd a z,child_row s.right (t.second hF) he b z⟩

end J2.CoverTilt
