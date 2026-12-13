module

public import J2.ThreeFives.Early
public import J2.Check.Local

/-! # The quadratic centres and exclusion of a double zero centre -/

@[expose] public section
noncomputable section
namespace J2.ThreeFives
open Polynomial Poles Residue

variable {K : Type*} [Field K] {P Q R : Plane K} {m n E F r s : ℕ} {J z : K}
    {f : Polynomial K}

theorem radial_zero (hb : Bound (inward 8 1) P (-(E:ℤ))) (hc : Bound (dir 2 1) P (2*E)) :
    slice (radial E P) 0 = 0 := by
  ext i
  rw [slice_coeff,Check.entry_radial,coeff_zero]
  by_cases hi : entry P i 0 = 0
  · rw [hi,mul_zero]
  have hm := MvPolynomial.mem_support_iff.mpr hi
  have h₁ := hb _ hm
  have h₂ := hc _ hm
  rw [wt_inward,idx_left,idx_right] at h₁
  rw [wt_idx,dir_zero] at h₂
  simp [show i = E by omega]

theorem no_zero (hj : localJac E F P Q = MvPolynomial.C J*x K^n) (hn : J ≠ 0)
    (hp : Bound (inward 8 1) P (-(E:ℤ))) (hq : Bound (inward 8 1) Q (-(F:ℤ)))
    (hb : Bound (dir 2 1) P (2*E)) (hc : Bound (dir 2 1) Q (2*F)) : False := by
  have hh := congrArg (fun U => slice U 0) hj
  rw [slice_scale] at hh
  simp [localJac,slice_sub,slice_mul,slice_x_pow,radial_zero hp hb,radial_zero hq hc,hn] at hh

theorem quadratic_shift {z : K} (hp : Level (dir 1 2) P m) (a : K)
    (ho : (faceCol (dir 1 2) (m*2) P).rootMultiplicity (z+a) ≠ 0) :
    (faceCol (dir 1 2) (m*2) (subst (x K) (shiftY 2 a) P)).rootMultiplicity z =
      (faceCol (dir 1 2) (m*2) P).rootMultiplicity (z+a) := by
  have hn : faceCol (dir 1 2) (m*2) P ≠ 0 := by
    intro he
    exact ho (by rw [he,rootMultiplicity_zero])
  have hb : Bound (dir 1 2) P (m*2) := by simpa [Level] using hp
  have hh := hb.subst (bound_x K _) (bound_shiftY (n := 2) (by decide) a)
  rw [faceCol,← hh.border_reindex,reindex_shear (by decide),border_center,hb.border_reindex]
  change ((faceCol (dir 1 2) (m*2) P).comp (X+C a)).rootMultiplicity z = _
  rw [order_comp hn (by simp),eval_add,eval_X,eval_C]

variable [CharZero K] [IsAlgClosed K] (h : RightOrders P m E) (hm : m = 2*E)
include h hm

omit [CharZero K] in
theorem choose_root (hp : Level (dir 1 2) P m) :
    ∃ a : K, (faceCol (dir 1 2) (m*2) P).rootMultiplicity a = m ∨
      (faceCol (dir 1 2) (m*2) P).rootMultiplicity a = E := by
  let f := faceCol (dir 1 2) (m*2) P
  have he := h.ep
  have ht : Top (dir 1 2) P (m*2) := top_of_mem (by simpa [Level] using hp) h.vertex (by simp [wt_idx])
  have hn : f ≠ 0 := ht.faceCol_ne (by decide)
  have hd : f.natDegree = m := by simpa [f] using hp.faceCol_degree h.vertex (by decide) (by decide)
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_root f (by
    rw [degree_eq_natDegree hn,hd]
    exact_mod_cast (by omega : m ≠ 0))
  have hh := (rootMultiplicity_pos hn).mpr ha
  have hl := (order_le_degree f a).trans_eq hd
  by_cases h' : f.rootMultiplicity a = m
  · exact ⟨a,.inl h'⟩
  have hv : E ∣ f.rootMultiplicity a := h.orders (by decide)
    (by rw [dir_zero,one_mul]; omega) ht a
  have := Nat.le_of_dvd hh hv
  have := Nat.le_of_dvd (show 0 < m-f.rootMultiplicity a by omega)
    (Nat.dvd_sub (hm ▸ dvd_mul_left E 2) hv)
  exact ⟨a,.inr (show f.rootMultiplicity a = E by omega)⟩

theorem other_root (hp : Level (dir 1 2) P m)
    (ho : (faceCol (dir 1 2) (m*2) P).rootMultiplicity 0 = E) :
    ∃ a : K, a ≠ 0 ∧ (faceCol (dir 1 2) (m*2) P).rootMultiplicity a = E := by
  let f := faceCol (dir 1 2) (m*2) P
  have he := h.ep
  have ht : Top (dir 1 2) P (m*2) := top_of_mem (by simpa [Level] using hp) h.vertex (by simp [wt_idx])
  have hn : f ≠ 0 := ht.faceCol_ne (by decide)
  have hd : f.natDegree = m := by simpa [f] using hp.faceCol_degree h.vertex (by decide) (by decide)
  have hg : Gaps 1 f := fun _ _ _ _ _ => by omega
  change f.rootMultiplicity 0 = E at ho
  obtain ⟨a,ha,hl,hu⟩ := hg.order_at_zero hn (by omega)
  have hdv : E ∣ f.rootMultiplicity a := h.orders (by decide)
    (by rw [dir_zero,one_mul]; omega) ht a
  have := Nat.le_of_dvd hl hdv
  exact ⟨a,ha,show f.rootMultiplicity a = E by omega⟩

end J2.ThreeFives
