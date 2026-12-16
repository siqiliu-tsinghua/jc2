module

public import J2.Minors.Bound
public import Mathlib.Algebra.Polynomial.Reverse
public import J2.MomentOrder.Hankel

/-! # Reflection of ordinary moment determinants -/

@[expose] public section
noncomputable section
namespace J2.Minors
open Polynomial Matrix Residue Hankel Moment

variable {K : Type*} [Field K] {P Q B D : Plane K}
  {h i j m N d k l E F a b n : ℕ} {c : ℤ} {z : K}
  {I J U V : Fin h → ℕ} {M L : ℕ → K[X]}
    {γ : ℕ} {R : Plane K}

private theorem reflect_prod (f : Fin h → K[X]) (w : Fin h → ℕ)
    (hw : ∀ r, (f r).natDegree ≤ w r) (s : Finset (Fin h)) :
    reflect (∑ r ∈ s, w r) (∏ r ∈ s, f r) = ∏ r ∈ s, reflect (w r) (f r) := by
  induction s using Finset.induction_on with
  | empty => simp [reflect_one]
  | @insert r s hr ih =>
    rw [Finset.sum_insert hr,Finset.prod_insert hr,Finset.prod_insert hr,
      reflect_mul _ _ (hw r) ((natDegree_prod_le s f).trans
        (Finset.sum_le_sum fun j _ => hw j)),ih]

theorem reflect_det {A G : Matrix (Fin h) (Fin h) K[X]} {w : Fin h → Fin h → ℕ}
    (hw : ∀ r s, (A r s).natDegree ≤ w r s) (he : ∀ r s, reflect (w r s) (A r s) = G r s)
    (ht : ∀ σ : Equiv.Perm (Fin h), (∑ s, w (σ s) s) = n) :
    reflect n A.det = G.det := by
  let ρ : K[X] →+ K[X] :=
    ⟨⟨reflect n,reflect_zero⟩,fun x y => reflect_add x y _⟩
  change ρ A.det = _
  rw [det_apply',det_apply',map_sum]
  apply Finset.sum_congr rfl
  intro σ _
  have hd : reflect n (∏ r, A (σ r) r) = ∏ r, G (σ r) r := by
    rw [← ht σ,reflect_prod (fun r => A (σ r) r) (fun r => w (σ r) r)
      (fun r => hw (σ r) r)]
    exact Finset.prod_congr rfl fun r _ => he _ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e|e <;> simp [ρ,e,hd,reflect_neg]

open MomentOrder

theorem reflect_entry (t : Residue.Table P Q R m n γ) (hw : k+(m-1)*γ = n*γ) :
    (slice R (m-1)).natDegree ≤ k ∧ reflect k (slice R (m-1)) = back R γ m n := by
  have hd : (slice R (m-1)).natDegree ≤ k := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro l hl
    rw [slice_coeff]
    by_contra hn
    have hu := t.numerator _ (MvPolynomial.mem_support_iff.mpr hn)
    rw [wt_dir,idx_left,idx_right,mul_one,← Nat.cast_mul,← Nat.cast_add,← Nat.cast_mul] at hu
    omega
  refine ⟨hd,?_⟩
  ext l
  rw [coeff_reflect,slice_coeff]
  rcases le_or_gt l k with hl|hl
  · rw [revAt_le hl,back_coeff t (i := k-l) (by omega)]
  rw [revAt_eq_self_of_lt hl,← slice_coeff,coeff_eq_zero_of_natDegree_lt (hd.trans_lt hl)]
  exact (coeff_eq_zero_of_natDegree_lt ((back_bound t (k := 0) (l := k)
    (by omega) (by omega)).trans_lt hl)).symm

def forward (R : ℕ → Plane K) (m : ℕ) (j : ℕ) := slice (R j) (m-1)

def reflected (R : ℕ → Plane K) (γ m n j : ℕ) := back (R j) γ m (j+n)

variable {T : ℕ → Plane K}

theorem mirror (t : ∀ j, Residue.Table P (y K^j*Q) (T j) m (j+n) γ)
    (hw : k+(m-1)*γ = n*γ) (I J : Fin h → ℕ) :
    reflect (h*k+((∑ r, I r)+(∑ s, J s))*γ) (block (forward T m) I J).det =
      (block (reflected T γ m n) I J).det := by
  have hh (j : ℕ) := reflect_entry (t j)
    (k := k+j*γ) (by rw [add_mul]; omega)
  apply reflect_det (w := fun r s => k+(I r+J s)*γ)
    (fun r s => (hh _).1) (fun r s => (hh _).2)
  intro σ
  rw [Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_add_distrib,Equiv.sum_comp]
  simp

theorem forward_table (t : ∀ j, Residue.Table P (y K^j*Q) (T j) m (j+n) γ) :
    Table P Q P m N d (forward T m) :=
  fun j _ => ⟨_,(t j).forward N,rfl⟩

theorem reverse_table (t : Residue.Table P Q R m n γ)
    (u : ∀ j, Residue.Table P (y K^j*Q) (T j) m (j+n) γ) :
    Table (invert γ m P) (invert γ n Q) (invert γ m P) m N d (reflected T γ m n) := by
  intro j _
  have h := (u j).reverse N
  rw [t.invert_moment] at h
  exact ⟨_,h,rfl⟩

theorem ceiling [CharZero K] [IsAlgClosed K] (t : Residue.Table P Q R m n γ)
    (u : ∀ j, Residue.Table P (y K^j*Q) (T j) m (j+n) γ)
    (hm : 0 < m) (hw : k+(m-1)*γ = n*γ)
    (hs : Ratio (invert γ m P) (invert γ n Q) E F c) (hc : c*m ≤ E)
    (hI : ∀ r, I r ≤ d) (hJ : ∀ s, J s ≤ d)
    (he : i+j = h*k+((∑ r, I r)+(∑ s, J s))*γ)
    (hh : ((h:ℤ)*E+j-h*F)*m < (h:ℤ)*h*E) : (block (forward T m) I J).det.coeff i = 0 := by
  have heq := mirror u hw I J
  rw [← he] at heq
  have he' := congrArg (fun f : K[X] => f.coeff j) heq
  simp only [coeff_reflect,revAt_le (Nat.le_add_left j i),Nat.add_sub_cancel] at he'
  rw [he']
  by_contra hn
  exact hh.not_ge ((reverse_table (N := j+(h+2*d+1)*E+1) t u).order hm hs hc
    (Nat.lt_succ_self _) hI hJ hn)

end J2.Minors
