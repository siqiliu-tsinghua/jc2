module

public import J2.Cluster.Focus
public import J2.Residue.Two
public import J2.Residue.Dilate
public import J2.Poles.Outer

/-! # Lowering a parent column while preserving the focused child -/

@[expose] public section
noncomputable section
namespace J2.Poles
open MvPolynomial Residue Cluster

variable {K : Type*} [Field K] {P Q R : Plane K}
    {k l m n c γ i j r t N : ℕ} {z a b J : K} {A : Plane K → Plane K → Prop}

/-- The child column after one integral step, a centering, and two
independent constant normalizations. -/
def child (k : ℕ) (a z : K) (P : Plane K) := C a*center z (focus 1 1 k P)

structure Nested (P Q : Plane K) (k l : ℕ) (A : Plane K → Plane K → Prop) : Prop where
  left : Bound (inward 1 1) P (-(k:ℤ))
  right : Bound (inward 1 1) Q (-(l:ℤ))
  realize : ∃ a b z : K, a ≠ 0 ∧ A (child k a z P) (child l b z Q)

def Stable (A : Plane K → Plane K → Prop) : Prop :=
  ∀ {U V : Plane K} {i : ℕ} (z : K), 0 < i → A U V →
    A (subst (x K) (shiftY i z) U) (subst (x K) (shiftY i z) V)

theorem child_right (hp : Bound (inward 1 1) P (-(k:ℤ))) :
    Bound (dir (-1) 1) (child k a z P) k := by
  have hh : Bound (dir (-1) 1) (focus 1 1 k P) k := by
    intro d hd
    obtain ⟨t,ht,rfl⟩ := reindex_hit hd
    rw [wt_dir,idx_left,idx_right,Nat.cast_one,one_mul,
      Int.toNat_of_nonneg (sub_nonneg.mpr (hp _ ht)),wt_inward]
    omega
  exact (hh.subst (bound_x _ _) (bound_center (by decide) z)).C_mul _

theorem child_left (hp : Bound (inward 1 1) P (-(k:ℤ)))
    (hu : Level (dir 1 1) P m) (he : k+i = m) :
    Bound (axis 0) (child k a z P) i := by
  have hh : Bound (axis 0) (focus 1 1 k P) i := by
    intro d hd
    obtain ⟨t,ht,rfl⟩ := reindex_hit hd
    have hl := hu _ ht
    rw [wt_dir,dir_one] at hl
    rw [wt_axis,idx_left,Nat.cast_one,one_mul,
      Int.toNat_of_nonneg (sub_nonneg.mpr (hp _ ht)),wt_inward]
    omega
  exact (hh.subst (bound_x _ _) (bound_center (by decide) z)).C_mul _

theorem step_inward (hp : Bound (inward 1 1) P (-(k:ℤ))) (i : ℕ) (z : K) :
    Bound (inward 1 1) (subst (x K) (shiftY (i+1) z) P) (-(k:ℤ)) :=
  hp.subst (bound_x _ _) (bound_shiftY (by simp [inward]) z)

theorem child_shift (hp : Bound (inward 1 1) P (-(k:ℤ))) (i : ℕ) (u : K) :
    child k a z (subst (x K) (shiftY (i+1) u) P) =
      subst (x K) (shiftY i u) (child k a z P) := by
  have hh : focus 1 1 k (subst (x K) (shiftY (i+1) u) P) =
      subst (x K) (shiftY i u) (focus 1 1 k P) := by
    apply mul_left_cancel₀ (pow_ne_zero k (show x K ≠ 0 from X_ne_zero _))
    have he {W : Plane K} (hw : Bound (inward 1 1) W (-(k:ℤ))) :
        zoom 1 1 W = x K^k*focus 1 1 k W := by
      simpa only [focus,Nat.cast_one,one_mul] using
        (zoom_eq (a := 1) (b := 1) (m := k) (P := W) (by simpa using hw))
    rw [← he (step_inward hp i u),show x K^k*subst (x K) (shiftY i u) (focus 1 1 k P) =
      subst (x K) (shiftY i u) (x K^k*focus 1 1 k P) by rw [map_mul,map_pow,subst_x],← he hp]
    simp only [zoom,pow_one,subst_subst,subst_x,shiftY,map_add,map_mul,subst_y,subst_C,map_pow]
    congr 2
    ring
  rw [child,child,hh,center,map_mul,subst_C,subst_subst,subst_subst,subst_x,subst_x]
  simp only [shiftY,map_add,subst_y,map_mul,map_pow,subst_x,subst_C,add_right_comm]

theorem Nested.shift (h : Nested P Q k l A) (hs : Stable A) (u : K) (hi : 1 < i) :
    Nested (subst (x K) (shiftY i u) P) (subst (x K) (shiftY i u) Q) k l A := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  obtain ⟨a,b,z,ha,hz⟩ := h.realize
  refine ⟨step_inward h.left i u,step_inward h.right i u,a,b,z,ha,?_⟩
  rw [child_shift h.left,child_shift h.right]
  exact hs u (by omega) hz

theorem Nested.cap (h : Nested P Q k l A) (hp : Level (dir 1 1) P m)
    (hq : Level (dir 1 1) Q n) (hi : k+i = m) (hj : l+j = n) :
    ∃ U V : Plane K, A U V ∧ Bound (axis 0) U i ∧ Bound (axis 0) V j := by
  obtain ⟨a,b,z,_,hh⟩ := h.realize
  exact ⟨_,_,hh,child_left h.left hp hi,child_left h.right hq hj⟩

theorem Nested.nonzero (h : Nested P Q k l A)
    (ha : ∀ {U V}, A U V → AtIndex U V k N j 0 → False)
    (hp : Value P Q k t i 0) (hk : 0 < k) (hj : j+l = i+(k-1))
    (ht : k+(l+N) ≤ t) : False := by
  obtain ⟨a,b,z,hn,hh⟩ := h.realize
  obtain ⟨B,R,hB,hR⟩ := hp.next hk (by decide : 0 < 1) (by decide : 0 < 1) (n := l)
    (by simpa using h.left) (by simpa using h.right)
    (j := j) (M := N) (by simpa) (by simpa)
  have hv := (hB.shift z).scale 1 (one_ne_zero (α := K)) hn b
  simp only [dilate,map_one,one_mul,subst_id] at hv
  refine ha hh ⟨_,_,hv,?_⟩
  rw [entry,coeff_C_mul,← entry,shift_entry hB.low hk,hR,mul_zero]

end J2.Poles
