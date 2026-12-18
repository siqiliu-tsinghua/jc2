module

public import J2.Split360.Nine.Match

/-! # Closure of symmetry under the two root expansions -/

@[expose] public section
noncomputable section
namespace J2.Split360.Nine
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {P Q R H U V T B W G F : Plane K} {z u v a b t w c e J : K}
    {f g p q r s d L M A D : K[X]} {m n i j k l N : ℕ}

theorem balanced_one (hd : p.natDegree ≤ 1) (he : p.eval 0+p.eval b=0) : Balanced b 1 p := by
  refine ⟨hd,?_⟩
  rw [coeff_reflect,coeff_reflect,revAt_le (by decide : 1≤1),revAt_zero,
    Nat.sub_self,Nat.cast_one]
  have hv := eq_X_add_C_of_natDegree_le_one hd
  rw [hv,eval_add,eval_add,eval_mul,eval_mul,eval_C,eval_X,eval_X,eval_C,eval_C,eval_C] at he
  linear_combination he

variable [CharZero K]

theorem Sides.balanced (h : Sides G U V b u v a c) (hu : u+v=0)
    (hi : i < 13) : Balanced b i (term 6 36 G i) := by
  rcases (by omega : i=2*(i/2) ∨ i=2*(i/2)+1) with he|he
  · exact pair_balance (term_degree h.degree 6 i) (h.sixth (by omega)) he.le
  let k := i/2
  have hk : k ≤ 5 := by dsimp [k]; omega
  obtain ⟨p,hp,hd⟩ := h.linear hk
  have hh : p.eval 0+p.eval b=0 := by
    apply mul_left_cancel₀ h.left.nz
    linear_combination h.matching hk hp + p.eval 0*hu
  rw [he]
  change Balanced b (2*k+1) (term 6 36 G (2*k+1))
  rw [hp]
  exact ((Balanced.span b).times k).mul (balanced_one hd hh)

theorem Sides.finish (h : Sides G U V b u v a c)
    (hf : term 6 36 G 7=pair b^3*f) (he : f.eval 0+f.eval b=0) : Symmetric b G := by
  have hu := h.antisymmetric hf he
  exact finish_rows h.monic (fun _ hi => h.balanced hu hi) (fun _ hi hn => h.last hi hn)

end J2.Split360.Nine
