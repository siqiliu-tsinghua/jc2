module

public import J2.IntegralThree.Arc
public import J2.IntegralAxis.Model
public import J2.Residue.Regular
public import J2.Coefficients.Translation

/-! # Integral shifts give a polynomial change and the cubic–quartic model -/

@[expose] public section
noncomputable section
namespace J2.IntegralThree
open IntegralAxis TwoRoots MvPolynomial Residue

variable {K : Type*} [Field K] {P Q H F G : Plane K} {R A f : Polynomial K}
  {e p m n E c k : ℕ} {a b z J : K}

theorem translate {r s : ℕ} (path : Shifts r s c k (center a P) (center a Q) F G) :
    ∃ A : Polynomial K, A.eval 0 = a ∧ F = translateY A P ∧ G = translateY A Q := by
  induction path with
  | refl => exact ⟨Polynomial.C a,by simp,by simp [translateY,center],by simp [translateY,center]⟩
  | @push _ _ _ i w _ t _ _ _ ih =>
    obtain ⟨A,hA,rfl,rfl⟩ := ih
    refine ⟨Polynomial.C w*Polynomial.X^i+A,by simp [t.ap.ne',hA],?_,?_⟩ <;>
      simp [translateY,subst_subst,subst_along,shiftY,add_assoc]

theorem bound (hp : 0 < p) (ha : A.eval 0 ≠ 0) (hb : b ≠ 0)
    (hv : border F = Polynomial.C b*Polynomial.X)
    (hw : embed K F + valueAt p A (embed K F) (along R) = (X₀ K)⁻¹^p)
    (hl : Level (dir 1 1) P E) (hg : Grid P (p-1) p E) (he : E = p*n+e)
    (ht : Bound (inward p 1) (translateY A P) (-((p:ℤ)*n))) :
    Bound (axis 0) (fold R (chart p E P)) e := by
  refine fold_bound (by simpa [Level] using hl) hg hp ha hb (arc_border hp A) hv hw he ?_
  rw [← Nat.cast_mul] at ht
  have hh := zoom_eq (a := p) (b := 1) ht
  refine ⟨reindex (inward p 1) (-(↑(p*n:ℕ):ℤ)) 1 (translateY A P),?_⟩
  rw [Nat.cast_one] at hh
  rw [← hh,zoom,translateY,subst_subst]
  simp [arc,subst_along]

variable [CharZero K]

theorem model (h : UnitFace 3 4 m c p P Q f J) (ha : A.eval 0 ≠ 0)
    (ht : Tie (translateY A P) (translateY A Q) 3 4 k p 1)
    (ho : f.rootMultiplicity 0 = 1) (he : m = p*k+1) (hk : 2 ≤ k)
    (hc : c = 2+(p*(k-2)+(p-1))) :
    ∃ (F G : Plane K) (R : Polynomial K) (L : K), Model p k F G R L := by
  obtain ⟨R,V,b,hd,hb,hv,hw⟩ := bend ht.ap ha
  suffices ∃ F G L, Model p k F G R L by
    obtain ⟨F,G,L,hM⟩ := this
    exact ⟨_,_,_,_,hM⟩
  refine h.model_of_bounds ht.ap hd ?_ ?_ ho he hk hc
  · exact bound ht.ap ha hb hv hw h.low h.a.grid (n := 3*k)
      (by rw [he]; ring) (by simpa using ht.first)
  · exact bound ht.ap ha hb hv hw h.high h.b.grid (n := 4*k)
      (by rw [he]; ring) (by simpa using ht.second)

end J2.IntegralThree
