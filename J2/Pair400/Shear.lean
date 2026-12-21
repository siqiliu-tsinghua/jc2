module

public import J2.Pair400.Reverse
public import J2.Poles.ReverseFace

/-! # 共同八阶平移给出两个总次数界 -/

@[expose] public section
noncomputable section
namespace J2.Pair400
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] {P Q U V R S T H : Plane K}
    {a b c d e t z w J : K} {f g p q : K[X]} {i j m n l r s k : ℕ}

open Light
variable {A : ℤ}

theorem trim (p : K[X]) :
    ∃ u : K[X], u.natDegree ≤ 9 ∧
      ∀ (R : Plane K) (m : ℕ), Deep 8 m (translateY p R) → Deep 8 m (translateY u R) := by
  let u := p %ₘ X^8
  let v := p /ₘ X^8
  have hd : u.natDegree < 8 := by
    have hh : (X:K[X])^8 ≠ 1 := by
      intro h
      have := congrArg natDegree h
      rw [natDegree_X_pow,natDegree_one] at this
      omega
    simpa [u] using natDegree_modByMonic_lt p (monic_X_pow 8) hh
  refine ⟨u,by omega,?_⟩
  intro R m hp
  have he : u+X^8*v = p := modByMonic_add_div p _
  have h := map_dvd (subst (x K) (y K-along v)) (deep_iff_dvd.mp hp)
  rw [map_pow,subst_x,subst_subst,subst_x,map_add,map_mul,map_pow,subst_x,
    subst_y,subst_along,← he,map_add,map_mul,map_pow,along_X] at h
  apply deep_iff_dvd.mpr
  rwa [show x K^8*(y K-along v)+(along u+x K^8*along v) = x K^8*y K+along u by ring] at h

theorem shear (p : K[X]) :
    ∃ u : K[X], ∀ (R : Plane K) (A : ℤ) (m : ℕ), Bound (dir 1 9) R A →
      Deep 8 m (translateY p (reindex (dir 1 9) A 1 R)) →
      Bound (dir 1 1) (translateY u R) (A-m) := by
  obtain ⟨q,hq,hh⟩ := trim p
  let w := dir 1 9
  obtain ⟨u,hu⟩ := (reindex_y (w := w) 9 (along_bound q)).of_along
  refine ⟨u,?_⟩
  intro R A m hr hd
  have hy : Bound w (y K+along q) (w 1) := (bound_y K w).add (along_degree hq 9)
  have hb := hr.invert_level.subst (bound_x K w) hy
  have he := hr.invert_level.reindex_subst (bound_x K w) hy (reindex_x K w)
  have hv := reindex_ypow K w 1
  simp only [Nat.cast_one,one_mul,pow_one] at hv
  rw [map_add,hv,dir_one,hu,hr.invert_twice] at he
  have ht := hb.reverse_slope (hh _ _ hd)
  rw [he,one_mul,one_mul,← sub_eq_add_neg] at ht
  exact ht

theorem Raised.low (h : Raised (X-C d) n P R) (hp : Bound (dir 1 4) P A)
    (hv : Deep 8 m (translateY p (reindex (dir 1 4) A 1 P))) :
    Deep 8 m (translateY ((1-C d*X)^5*p) (reindex (dir 1 9) (n+A) 1 R)) :=
  ((h.reverse hp).translate p).deep (by simp) hv

variable [CharZero K] [IsAlgClosed K]

theorem Outward.small (h : Outward P Q J) (hp : Bound (dir 1 6) P 315)
    (ht : Tall P 15 4 (border P)) (hq : border Q ≠ 0)
    (hr : Raised (X-C d) 15 P R) (hs : Raised (X-C d) 20 Q S) :
    ∃ u : K[X], Bound (dir 1 1) (translateY u R) 30 ∧ Bound (dir 1 1) (translateY u S) 40 := by
  obtain ⟨b,p,_,hP,hQ,hP',hQ'⟩ := h.obtain_outer hp ht hq
  obtain ⟨u,hu⟩ := shear ((1-C d*X)^5*p)
  refine ⟨(X-C d)^5*b+u,?_⟩
  rw [translate_sum,translate_sum]
  exact ⟨hu _ _ _ ((hr.translate b).weight (natDegree_X_sub_C _) hP) ((hr.translate b).low hP hP'),
    hu _ _ _ ((hs.translate b).weight (natDegree_X_sub_C _) hQ) ((hs.translate b).low hQ hQ')⟩

end J2.Pair400
