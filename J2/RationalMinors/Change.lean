module

public import J2.Minors.Reflect
public import J2.Residue.Directional
public import J2.Residue.LinearWeight

/-! # Directional changes of weighted determinants of polynomial rows -/

@[expose] public section
noncomputable section
namespace J2.RationalMinors
open Polynomial Residue Minors

variable {K : Type*} [Field K] {P Q B R S T U V : Plane K}
    {f g p q A D : K[X]} {a b e r s t u v : ℤ} {i j h k m n l d E F N : ℕ}
    {I J : Fin h → ℕ} {M L : ℕ → K[X]}

/-- The univariate change induced on a row by a directional chart.
Its exponent offset may be negative. -/
structure Change (a b t : ℤ) (f g : K[X]) : Prop where
  bound : Bound (dir a b) (along f) t
  plane : reindex (dir a b) t 1 (along f) = along g

namespace Change

theorem mul (hf : Change a b t f g) (hp : Change a b u p q) :
    Change a b (t+u) (f*p) (g*q) := by
  constructor <;> rw [map_mul]
  · exact hf.bound.mul hp.bound
  rw [hf.bound.reindex_mul hp.bound,hf.plane,hp.plane,map_mul]

theorem neg (hf : Change a b t f g) : Change a b t (-f) (-g) := by
  constructor
  · rw [map_neg,← zero_sub]
    exact (bound_zero _ _).sub hf.bound
  rw [map_neg,map_neg,hf.plane,map_neg]

theorem sum {ι : Type*} {s : Finset ι} {f g : ι → K[X]}
    (ht : ∀ i ∈ s, Change a b t (f i) (g i)) :
    Change a b t (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  constructor
  · rw [map_sum]; exact bound_sum fun i hi => (ht i hi).bound
  rw [map_sum,map_sum,map_sum]
  exact Finset.sum_congr rfl fun i hi => (ht i hi).plane

theorem prod {ι : Type*} {s : Finset ι} {f g : ι → K[X]} {w : ι → ℤ}
    (ht : ∀ i ∈ s, Change a b (w i) (f i) (g i)) :
    Change a b (∑ i ∈ s, w i) (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty,Finset.prod_empty]
    constructor
    · simpa using (bound_C (dir a b) (1:K))
    rw [map_one,← map_one (MvPolynomial.C : K →+* Plane K),reindex_C]; simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi,Finset.prod_insert hi]
    exact (ht i (Finset.mem_insert_self _ _)).mul (ih fun j hj => ht j (Finset.mem_insert_of_mem hj))

theorem pow (hf : Change a b t f g) (n : ℕ) : Change a b (n*t) (f^n) (g^n) := by
  constructor <;> rw [map_pow]
  · exact hf.bound.pow n
  rw [hf.bound.reindex_pow,hf.plane,map_pow]

theorem det {U V : Matrix (Fin h) (Fin h) K[X]} {w : Fin h → Fin h → ℤ}
    (ht : ∀ i j, Change a b (w i j) (U i j) (V i j))
    (he : ∀ σ : Equiv.Perm (Fin h), (∑ j, w (σ j) j) = t) : Change a b t U.det V.det := by
  rw [Matrix.det_apply',Matrix.det_apply']
  apply sum
  intro σ _
  have hh := prod (s := Finset.univ) (w := fun j => w (σ j) j)
    (f := fun j => U (σ j) j) (g := fun j => V (σ j) j) (fun j _ => ht _ _)
  rw [he] at hh
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h₁|h₁
  · simpa [h₁] using hh
  simpa [h₁] using hh.neg

theorem minor (ht : ∀ i ≤ 2*d, Change a b (t+i*b) (M i) (L i))
    (hI : ∀ i, I i ≤ d) (hJ : ∀ j, J j ≤ d) :
    Change a b (h*t+((∑ i, (I i:ℤ))+(∑ j, (J j:ℤ)))*b) (block M I J).det (block L I J).det := by
  refine det (w := fun i j => t+↑(I i+J j:ℕ)*b)
    (fun i j => ht _ (Nat.add_le_add (hI i) (hJ j) |>.trans (by omega))) ?_
  intro σ
  simp only [Nat.cast_add,Finset.sum_add_distrib,← Finset.sum_mul]
  rw [Equiv.sum_comp σ (fun i => (I i:ℤ))]
  simp

theorem hit (h : Change a b t f g) (ha : a ≠ 0) (hi : f.coeff i ≠ 0) :
    ∃ j : ℕ, (i:ℤ)*a+j = t ∧ g.coeff j ≠ 0 := by
  have he : entry (along f) i 0 ≠ 0 := by
    rw [← slice_coeff,slice_along,ite_eq_left rfl]; exact hi
  have ht := h.bound _ (MvPolynomial.mem_support_iff.mpr he)
  rw [wt_dir,idx_left,idx_right,Nat.cast_zero,zero_mul,add_zero] at ht
  have hh : (i:ℤ)*a+(↑(t-i*a).toNat:ℤ) = t := by omega
  refine ⟨_,hh,?_⟩
  have hu := h.bound.dir_entry (i := i) (j := 0) (u := (t-i*a).toNat) ha (by simpa only [Nat.cast_zero,zero_mul,add_zero] using hh)
  rw [h.plane,← slice_coeff,slice_along,ite_eq_left rfl] at hu
  exact hu.trans_ne he

end Change

theorem Change.back (h : Change a b t f g) (hi : g.coeff j ≠ 0) :
    ∃ i : ℕ, (i:ℤ)*a+j = t ∧ f.coeff i ≠ 0 := by
  have he : entry (reindex (dir a b) t 1 (along f)) j 0 ≠ 0 := by
    rw [h.plane,← slice_coeff,slice_along,ite_eq_left rfl]; exact hi
  obtain ⟨w,hw,hh⟩ := reindex_hit (MvPolynomial.mem_support_iff.mpr he)
  rw [idx_eq_iff] at hh
  have hh' := hh.2
  have ht := h.bound w hw
  rw [wt_dir,← hh.2,Nat.cast_zero,zero_mul,add_zero] at ht hh
  refine ⟨w 0,by omega,?_⟩
  have hn : entry (along f) (w 0) 0 ≠ 0 := by
    rw [hh',entry,idx_eta]; exact MvPolynomial.mem_support_iff.mp hw
  rwa [← slice_coeff,slice_along,ite_eq_left rfl] at hn

theorem Change.trailing (h : Change a b t f g) (ha : a ≠ 0)
    (hi : f.coeff i ≠ 0) (ht : ∀ k, f.coeff k ≠ 0 → (k:ℤ)*a ≤ i*a) :
    g ≠ 0 ∧ (i:ℤ)*a+g.natTrailingDegree = t := by
  obtain ⟨j,hj,hj'⟩ := h.hit ha hi
  have hn : g ≠ 0 := fun h => hj' (by rw [h,coeff_zero])
  have hu := natTrailingDegree_le_of_ne_zero hj'
  obtain ⟨k,hk,hk'⟩ := h.back (coeff_natTrailingDegree_ne_zero.mpr hn)
  have := ht k hk'
  exact ⟨hn,by omega⟩

theorem row (hp : Bound (dir a b) P r) (j : ℕ) :
    Change a b (r-j*b) (slice P j) (slice (reindex (dir a b) r 1 P) j) := by
  have hs {ι : Type} (s : Finset ι) (f : ι → Plane K) :
      slice (∑ t ∈ s, f t) j = ∑ t ∈ s, slice (f t) j := by simp [slice,stripe]
  rw [P.as_sum,map_sum,hs,hs]
  apply Change.sum
  intro w hw
  rw [reindex_term,monomial_pair,slice_scale,slice_scale,slice_xy,slice_xy]
  split
  · subst j
    have ht := hp w hw
    rw [wt_dir] at ht
    constructor
    · rw [map_mul,map_pow,along_C,along_X]
      exact (((bound_x _ _).pow _).C_mul _).mono (by rw [dir_zero]; omega)
    have he : (MvPolynomial.C (P.coeff w)*x K^(w 0)) =
        MvPolynomial.monomial (idx (w 0) 0) (P.coeff w) := by simp [monomial_pair]
    rw [map_mul,map_pow,along_C,along_X,he,reindex_term,wt_idx,idx_right,
      map_mul,map_pow,along_C,along_X,wt_dir,dir_zero,dir_one]
    simp only [Nat.cast_zero,zero_mul,add_zero,pow_zero,mul_one]
    rw [show r-w 1*b-w 0*a = r-(w 0*a+w 1*b) by ring]
  simp only [mul_zero]
  exact ⟨by rw [map_zero]; exact bound_zero _ _, by simp⟩

end J2.RationalMinors
