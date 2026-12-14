module

public import J2.LightJet.First

/-! # The residue at a cleared quadratic piece has zero first variation -/

@[expose] public section
noncomputable section
namespace J2.LightJet
open Polynomial Residue

variable {K : Type*} [Field K]
    {P Q U V R S H G : Plane K} {A B D F L M W : Polynomial K}
    {v z J d : K} {i m n N : ℕ} {T : Plane K}

theorem first_bound (h : Bound (axis 1) P ↑m) : (first P).natDegree ≤ m := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro j hj
  rw [coeff,← slice_coeff,h.slice_zero (by omega),coeff_zero]

theorem low_bound (h : Low P 2) : (border P).natDegree ≤ 1 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro j hj
  rw [← slice_border,low_iff.mp h _ (by omega),Polynomial.eval_zero]

theorem aux (ha : A.natDegree = 2) (hf : F.natDegree = 0) (hn : F ≠ 0)
    (hl : L.natDegree ≤ 1) (hg : (L*F+M*A).natDegree = 0) :
    M = 0 ∧ L.natDegree = 0 := by
  have hm : M = 0 := by
    by_contra hx
    have hv : (M*A).natDegree = M.natDegree+2 := by
      rw [natDegree_mul hx (by intro h; simp [h] at ha),ha]
    rw [natDegree_add_eq_right_of_natDegree_lt
      (natDegree_mul_le.trans_lt (by omega : L.natDegree+F.natDegree < (M*A).natDegree))] at hg
    omega
  rw [hm,zero_mul,add_zero] at hg
  refine ⟨hm,?_⟩
  by_cases h : L = 0
  · simp [h]
  rw [natDegree_mul h hn] at hg
  omega

theorem Flat.remainder (h : Flat Q) (hp : (border P).natDegree = 2)
    (hp' : (first P).natDegree ≤ 2) (g : Piece P Q U R 2 2) : Flat R := by
  obtain ⟨V,H,Z,T,_,he,hg⟩ := g.data
  have hu := g.monic.border_degree
  have hu' : (first U).natDegree ≤ 2 := first_bound g.monic.bound
  have he₀ := congrArg border he
  have he₁ := congrArg first he
  have hg₀ := congrArg border hg
  have hg₁ := congrArg first hg
  have hadd (P Q : Plane K) : first (P+Q) = first P+first Q := by simp [first]
  simp only [map_add,map_mul,map_pow,border_x,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,zero_mul,add_zero] at he₀ hg₀
  simp only [hadd,padded,add_zero] at he₁ hg₁
  simp only [LightJet.mul] at he₁ hg₁
  have hv : border V ≠ 0 := by intro hz; simp [he₀,hz] at hp
  have hv₀ : (border V).natDegree = 0 := by
    rw [he₀,natDegree_mul (by intro h; simp [h] at hu) hv,hu] at hp
    omega
  have hv₁ : (first V).natDegree = 0 := by
    by_cases hn : first V = 0
    · simp [hn]
    have hw : (border U*first V).natDegree ≤ 2 := by
      rw [eq_sub_of_add_eq' he₁.symm]
      compute_degree; omega
    rw [natDegree_mul (by intro h; simp [h] at hu) hn,hu] at hw
    omega
  obtain ⟨h₀,h₁⟩ := h
  rw [hg₀] at h₀
  obtain ⟨hh,hr⟩ := aux hu hv₀ hv (low_bound g.low) h₀
  have hr' : (first R).natDegree ≤ 1 := first_bound (by simpa [Low] using g.low)
  rw [hh,zero_mul,add_zero] at hg₁
  refine ⟨hr,(aux hu hv₀ hv hr' (M := first H) ?_).2⟩
  rw [show first R*border V+first H*border U = first Q-border R*first V by rw [hg₁]; ring]
  apply Nat.eq_zero_of_le_zero
  compute_degree; omega

theorem Cleared.vanish (h : Cleared P Q) (hp : (border P).natDegree = 2)
    (hp' : (first P).natDegree ≤ 2) (g : AtIndex P Q 2 2 1 v) : v = 0 := by
  obtain ⟨H,hH⟩ := h
  obtain ⟨U,R,hg,rfl⟩ := g
  have hh := (hH.remainder hp hp' (hg.sub_multiple H)).2
  rw [← coeff]
  exact coeff_eq_zero_of_natDegree_lt (by omega)

end J2.LightJet
