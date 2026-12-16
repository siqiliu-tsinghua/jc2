module

public import J2.FourLights.Signal
public import J2.MomentOrder.Ceiling

/-! # Two vanishing moments from the exterior total-degree bound -/

@[expose] public section
noncomputable section
namespace J2.FourLights
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V T W G : Plane K} {J u v w p z a b l : K}
    {f g L : K[X]} {D c m n i j q k N : ℕ}

open MomentOrder

omit [CharZero K] [IsAlgClosed K] in
theorem zero_child (hp : Bound (inward 1 1) P (-(k:ℤ))) (a z : K) :
    child k a z P = MvPolynomial.C a*focus 1 1 k (subst (x K) (shiftY 1 z) P) := by
  have hh := child_shift (a := a) (z := 0) hp 0 z
  simpa [child,center,shiftY] using hh.symm

/-- A weight of degree q on the child costs q extra orders on the parent.
The four other roots on the child and the two triples on the parent
are too light to contribute at either of the indices used here. -/
theorem late (h : ParentColumn P Q 36 54 24 5 7) (t : Table P Q R 36 54 1)
    (hp : Bound (inward 1 1) P (-24)) (hv : Bound (inward 1 1) Q (-36))
    (ha : a ≠ 0) (b z : K) (hq : q ≤ 2) (hj : 6 < j) (hu : j ≤ 8) :
    AtIndex (child 24 a z P) (y K^q*child 36 b z Q) 24 128 j 0 := by
  have h' := h.shear z (i := 1) (by decide) (by decide)
  obtain ⟨S,s⟩ := moment_table (t.shear (k := 1) (by decide) z) (by decide) (by decide) q
  let i := j + q + 13
  have he : entry S i (36-1) = 0 := by
    by_contra hn
    have := s.numerator _ (MvPolynomial.mem_support_iff.mpr hn)
    rw [wt_dir,idx_left,idx_right] at this
    unfold i at this
    omega
  have hw := (s.forward 256).select_power h'.root (by decide) (by decide) (i := i)
    (by unfold i; omega) (h'.source.multiple _) (by
      intro w hw _
      have := h'.light w hw
      refine ⟨by exact_mod_cast this,?_⟩
      have hx : (36:ℤ)+i-54 ≤ 5 := by unfold i; omega
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hx (by positivity)) (by omega))
  simp only [center,map_zero,add_zero,subst_id,he] at hw
  rw [← pow_one (subst (x K) (shiftY 1 z) Q)] at hw
  have hh := hw.weighted_child (by decide) (by decide : 0 < 1) (by decide : 0 < 1)
    (by simpa using step_inward (k := 24) hp 0 z)
    (n := 36) (by simpa using step_inward (k := 36) hv 0 z)
    (j := j) (by unfold i;omega) (M := 128) (by omega)
  rw [zero_child hp,zero_child hv]
  simpa only [pow_one] using hh.normalize_child ha b

theorem moments (t : FullClass 2 3 18 5 18 7 12 3 P Q R f J) (hn : Parent P 2 18 3) :
    ∃ U V : Plane K, ∃ g J, Site U V g J ∧
      AtIndex U (y K^1*V) 24 128 7 0 ∧ AtIndex U (y K^2*V) 24 128 8 0 := by
  have w : ParentColumn P Q 36 54 24 5 7 := by
    refine ⟨by decide,by decide,by decide,by decide,by decide,⟨_,t.table⟩,
      by rw [t.second];exact pow_ne_zero _ t.monic.ne_zero,?_,?_,J,t.jn,t.equation⟩
    · rw [t.first,order_pow t.monic.ne_zero,t.root]
    intro z hz
    rw [t.first,order_pow t.monic.ne_zero]
    have := Cover.two_orders t.monic.ne_zero hz
    rw [t.root,t.degree] at this
    rcases t.masses z with h|h <;> omega
  have g := opening t.toData.toFace t.root hn
  obtain ⟨U,V,u,v,hU,_,_⟩ := w.lower_of_child g stable
    (N := 128) (j := 6) (by rintro _ _ ⟨f,J,h⟩;exact h.signal)
    (i := 19) rfl rfl
  obtain ⟨T,t⟩ := u.tp
  obtain ⟨S,s⟩ := table t.monic (by decide) (by decide : 0 < 1)
    (by simpa [Level] using hU) (n := 54) (by simpa [Level] using u.second hU)
  obtain ⟨a,b,z,ha,f,J,h⟩ := v.realize
  exact ⟨_,_,_,_,h,late u s v.left v.right ha b z (by decide) (by decide) (by decide),
    late u s v.left v.right ha b z (by decide) (by decide) (by decide)⟩

end J2.FourLights
