module

public import J2.DoubleThirteen.Orders
public import J2.Octuple380.Source

/-! # The two weight bounds after the parabolic change of variables -/

@[expose] public section
noncomputable section
namespace J2.DoubleThirteen
open Polynomial Residue
open scoped Classical

variable {K : Type*} [Field K]
  {P Q U V H G R S T B : Plane K} {f g L F D A W C₀ : K[X]} {a b z J v w u κ t : K}
  {i j l k m n p q d N : ℕ}

variable {e : ℕ}

def outer := dir 2 1
def side := dir (-2) 4
def front (e : ℕ) (P : Plane K) := reindex side e 1 P
def rear (n : ℕ) (P : Plane K) := reindex outer n 1 P

theorem level (hp : Bound side P e) (ht : Bound outer P n) (he : e+n = m*5) :
    Level (dir 1 5) (front e P) m := by
  intro d hd
  obtain ⟨u,hu,rfl⟩ := reindex_hit hd
  have h := hp u hu
  have h' := ht u hu
  rw [wt_dir,dir_one,idx_left,idx_right,Int.toNat_of_nonneg (sub_nonneg.mpr h)]
  simp only [side,outer,wt_dir] at *
  omega

theorem both (hp : Bound side P e) (he : e+n = m*5) :
    invert 5 m (front e P) = rear n P := by
  unfold front rear invert
  rw [P.as_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro u hu
  have h := hp u hu
  rw [reindex_monomial,reindex_monomial,reindex_monomial,wt_dir,idx_left,idx_right,
    Int.toNat_of_nonneg (sub_nonneg.mpr h)]
  rw [show (↑m * (↑(5:ℕ):ℤ) - ((↑e-wt side u)*1+↑(u 1)*↑(5:ℕ))) = ↑n-wt outer u by
    simp only [side,outer,wt_dir]; omega]

theorem corner (hp : Bound side P e) (ht : Bound outer P n) (he : e+n = m*5) :
    (border (front e P)).coeff m = (border (rear n P)).coeff m := by
  rw [← both hp he,border_coeff,border_coeff]
  symm
  exact (level hp ht he).reindex_entry (i := 0) (u := 0) (j := m) (by simp)

theorem main_monic (hp : Bound side P e) (ht : Bound outer P n) (he : e+n = m*5)
    (hm : (border (rear n P)).coeff m = 1) : MonicY (front e P) m := by
  have hh := level hp ht he
  refine ⟨hh.axis_of_level (by decide),?_⟩
  rw [hh.slice_corner,corner hp ht he,hm,map_one]

theorem main_degree (hp : Bound side P e) (ht : Bound outer P n) (he : e+n = m*5)
    (hm : (border (rear n P)).coeff m ≠ 0) : (border (front e P)).natDegree = m := by
  apply natDegree_eq_of_le_of_coeff_ne_zero _ ((corner hp ht he).trans_ne hm)
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [border_coeff]
  by_contra hn
  have hh := (level hp ht he).axis_of_level (by decide) _ (MvPolynomial.mem_support_iff.mpr hn)
  rw [wt_axis,idx_right] at hh
  omega

end J2.DoubleThirteen
