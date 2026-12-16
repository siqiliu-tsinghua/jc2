module

public import J2.FourClusters.Point

/-! # Division preserving the degree bound and the cubic congruence -/

@[expose] public section
noncomputable section
namespace J2.FourClusters
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K]
    {P Q H R U V T W G A B D E : Plane K} {J u v w p q z a b l c : K}
    {f g L M : K[X]} {m n i j k N : ℕ}

variable {d e r s t : K}


open MvPolynomial (mem_support_iff support_add)

/-- The degree bound and the cubic congruence of the original table. -/
structure Band (P : Plane K) (e : ℤ) : Prop where
  bound : Bound (dir 1 1) P e
  grid : Grid P 2 3 e

namespace Band
variable {d₁ d₂ : ℤ}

theorem bound_grid (h : Band P d₁) (he : entry P i j ≠ 0) :
    (i:ℤ)+j ≤ d₁ ∧ (3:ℤ) ∣ (i:ℤ)+j-d₁ := by
  have hv := h.bound _ (mem_support_iff.mpr he)
  have ht := h.grid _ (mem_support_iff.mpr he)
  rw [wt_dir,idx_left,idx_right] at hv
  rw [idx_left,idx_right] at ht
  norm_num at ht hv
  omega

theorem zero (K : Type*) [Field K] (e : ℤ) : Band (0 : Plane K) e :=
  ⟨bound_zero _ _,fun d hd => by simp at hd⟩

theorem const (a : K) : Band (MvPolynomial.C a) 0 := ⟨bound_C _ _,grid_C a 2 3⟩

theorem left (K : Type*) [Field K] : Band (x K) 1 :=
  ⟨bound_x K _,grid_x K 2 3⟩

theorem right (K : Type*) [Field K] : Band (y K) 1 := by
  refine ⟨bound_y K _,?_⟩
  intro d hd
  rw [y,MvPolynomial.support_X,Finset.mem_singleton] at hd
  simp [hd]

theorem add (h : Band P d₁) (g : Band Q d₁) : Band (P+Q) d₁ := by
  refine ⟨h.bound.add g.bound,?_⟩
  intro d hd
  rcases Finset.mem_union.mp (support_add hd) with hd|hd
  · exact h.grid d hd
  exact g.grid d hd

theorem sub (h : Band P d₁) (g : Band Q d₁) : Band (P-Q) d₁ := by
  refine ⟨h.bound.sub g.bound,?_⟩
  intro d hd
  by_cases hd' : d ∈ P.support
  · exact h.grid d hd'
  apply g.grid d
  rw [MvPolynomial.mem_support_iff,MvPolynomial.coeff_sub] at hd
  rw [MvPolynomial.mem_support_iff,not_not] at hd'
  rw [MvPolynomial.mem_support_iff]
  rw [hd',zero_sub,neg_ne_zero] at hd
  exact hd

theorem mul (h : Band P d₁) (g : Band Q d₂) : Band (P*Q) (d₁+d₂) :=
  ⟨h.bound.mul g.bound,h.grid.mul g.grid⟩

theorem scale (h : Band P d₁) (c : K) : Band (MvPolynomial.C c*P) d₁ :=
  (zero_add d₁) ▸ (const c).mul h

theorem pow (h : Band P d₁) (m : ℕ) : Band (P^m) (m*d₁) :=
  ⟨h.bound.pow _,h.grid.pow _⟩

theorem widen (h : Band P d₁) (hl : d₁ ≤ d₂) (he : (3:ℤ) ∣ (d₂-d₁)) :
    Band P d₂ := by
  refine ⟨h.bound.mono hl,?_⟩
  intro d hd
  have := h.grid _ hd
  norm_num at this ⊢
  omega

theorem divide (hp : Band P m) (h : MonicY P m) (hm : 0 < m)
    (hq : Band Q d₁) :
    ∃ L R : Plane K, Q = P*L+R ∧ Low R m ∧ Band L (d₁-m) ∧ Band R d₁ := by
  obtain ⟨A,ht⟩ := bound_exists Q (axis 1)
  induction hn : A.toNat using Nat.strong_induction_on generalizing A Q with
  | h n ih =>
    by_cases hle : (m:ℤ) ≤ A
    · let W := along (slice Q A.toNat)*y K^(A-m).toNat
      have hw : Band W (d₁-m) := by
        have ht (d : Exponent) (hd : d ∈ W.support) :
            (d 0:ℤ)+d 1 ≤ d₁-m ∧ (3:ℤ) ∣ (d 0:ℤ)-2*d 1-(d₁-m) := by
          have he' := mem_support_iff.mp hd
          rw [← idx_eta d] at he'
          change entry W (d 0) (d 1) ≠ 0 at he'
          rw [← slice_coeff,show W = _ from rfl,slice_along_term] at he'
          split at he' <;> rename_i he
          · rw [slice_coeff] at he'
            have := hq.bound_grid he'
            omega
          exact (he' (coeff_zero _)).elim
        refine ⟨fun d hd => ?_,fun d hd => (ht d hd).2⟩
        rw [wt_dir,mul_one,mul_one]
        exact (ht d hd).1
      have ht' := hq.sub (show Band (P*W) d₁ by
        simpa only [add_sub_cancel] using hp.mul hw)
      obtain ⟨L,R,he,hr,hl,hw'⟩ := ih _ (by omega : (A-1).toNat < n) ht' _
        (h.cancel ht hle) rfl
      exact ⟨W+L,R,by rw [mul_add,add_assoc,← he]; ring,hr,hw.add hl,hw'⟩
    exact ⟨0,Q,by simp,ht.mono (by omega),zero ..,hq⟩

end Band

end J2.FourClusters
