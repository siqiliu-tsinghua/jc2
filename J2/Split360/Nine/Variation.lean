module

public import J2.Split360.Nine.Balanced
public import J2.GD.Positive.Theta

/-! # The first variation at infinity -/

@[expose] public section
noncomputable section
namespace J2.Split360.Nine
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {P Q R H U V T B W G F : Plane K} {z u v a b t w c e J : K}
    {f g p q r s d L M A D : K[X]} {m n i j k l N : ℕ}

def Symmetric (b : K) (G : Plane K) :=
  ∀ i : ℕ, i < 18 → Balanced b i (slice G (36-i))

def variation (b : K) (P : Plane K) :=
  2*coeffX P 1+C b*(36*border P-GD.radial (border P))

theorem high_zero (h : Bound (dir 1 1) G 36) (hm : 36 < i+j) :
    entry (atInfinity 36 G) i j=0 := by
  rw [atInfinity,entry,G.as_sum,map_sum,MvPolynomial.coeff_sum]
  apply Finset.sum_eq_zero
  intro l hl
  have hh := h l hl
  rw [wt_dir] at hh
  rw [reindex_monomial,MvPolynomial.coeff_monomial,wt_dir,ite_eq_right]
  rw [idx_eq_iff]
  omega

theorem variation_low (h : Bound (dir 1 1) G 36) (hs : Symmetric b G) :
    (variation b (atInfinity 36 G)).natDegree ≤ 18 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [variation,coeff_add,coeff_ofNat_mul,coeff_C_mul,coeff_sub,coeff_ofNat_mul,
    GD.radial_coeff,coeffX_coeff,border_coeff]
  change 2*entry (atInfinity 36 G) 1 j+
    b*(36*entry (atInfinity 36 G) 0 j-j*entry (atInfinity 36 G) 0 j)=0
  rcases lt_trichotomy 36 j with ht|ht|ht
  · rw [high_zero h (by omega : 36<1+j),high_zero h (by omega : 36<0+j)]
    ring
  · subst j
    rw [high_zero h (by decide : 36<1+36)]
    norm_num
  let k := 35-j
  have hn := (hs (k+1) (by dsimp [k];omega)).next
  have he : (k:K)+1+(j:K)=36 := by
    rw [← Nat.cast_add_one,← Nat.cast_add,show k+1+j=36 by dsimp [k];omega];norm_num
  rw [show 36-(k+1)=j by dsimp [k];omega,slice_coeff,slice_coeff] at hn
  rw [atInfinity,show ((36:ℕ):ℤ)=36 by decide,h.dir_entry (i:=k) (by decide) (by dsimp [k];norm_num;omega),
    h.dir_entry (i:=k+1) (by decide) (by dsimp [k];norm_num;omega)]
  linear_combination hn - b*entry G (k+1) j*he

end J2.Split360.Nine
