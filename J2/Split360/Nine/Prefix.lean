module

public import J2.Split360.Nine.Normalize

/-! # Fixing the two values of the reverse prefix -/

@[expose] public section
noncomputable section
namespace J2.Split360.Nine
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {P Q R H U V T B W G F : Plane K} {z u v a b t w c e J : K}
    {f g p q r s d L M A D : K[X]} {m n i j k l N : ℕ}

def revPair (b : K) := 1-C b*X

structure Prefix (b : K) (p f : K[X]) : Prop where
  short : f.natDegree ≤ 7
  endTerm : ∃ q W : K[X], reindex (dir 1 1) 7 1 (along f) = along q ∧
    revPair b^3*p-q=X^6*W

theorem makePrefix (hb : b ≠ 0) (p : K[X]) (u v : K) :
    ∃ f : K[X], Prefix b p f ∧ f.eval 0=u ∧ f.eval b=v := by
  have ht : ∃ q W : K[X], q.natDegree < 6 ∧ revPair b^3*p=q+X^6*W := by
    have hh : (X:K[X])^6 ≠ 1 := by
      intro h
      have := congrArg natDegree h
      rw [natDegree_X_pow,natDegree_one] at this
      omega
    exact ⟨_,_,by simpa using natDegree_modByMonic_lt _ (monic_X_pow 6) hh,
      (modByMonic_add_div _ _).symm⟩
  obtain ⟨q,W,hq,hW⟩ := ht
  let l := reflect 7 q
  let a := u-l.eval 0
  let c := (v-l.eval b-a)/b
  let f := l+C a+C c*X
  have hd : f.natDegree ≤ 7 := by
    apply (natDegree_add_le _ _).trans
    refine max_le ((natDegree_add_le _ _).trans (max_le (natDegree_reflect_le.trans
      (max_le le_rfl (by omega))) (by simp))) ?_
    exact (natDegree_C_mul_le _ _).trans (by simp)
  refine ⟨f,⟨hd,?_⟩,?_,?_⟩
  · obtain ⟨r,hr⟩ := (reindex_y (w:=dir 1 1) 7 (along_bound f)).of_along
    suffices X^6 ∣ revPair b^3*p-r by
      obtain ⟨w,hw⟩ := this
      exact ⟨r,w,hr,hw⟩
    apply X_pow_dvd_iff.mpr
    intro i hi
    have he : r.coeff i = f.coeff (7-i) := by
      have hx := (along_degree hd 1).dir_entry (by decide)
        (i:=7-i) (u:=i) (j:=0) (by omega)
      rw [show (↑(7:ℕ):ℤ)=7 by decide,hr,← slice_coeff,← slice_coeff,slice_along,
        slice_along,ite_eq_left rfl,ite_eq_left rfl] at hx
      exact hx
    rw [hW,coeff_sub,coeff_add,he,coeff_X_pow_mul' _ _ _,ite_eq_right (by omega),add_zero]
    rw [show f = _ from rfl,coeff_add,coeff_add,coeff_C_mul,coeff_X,coeff_C,
      ite_eq_right (by omega),ite_eq_right (by omega),mul_zero,add_zero,add_zero,
      show l = _ from rfl,coeff_reflect,revAt_le (by omega),show 7-(7-i)=i by omega,sub_self]
  · simp [f,a]
  simp only [f,eval_add,eval_mul,eval_C,eval_X,c,div_mul_cancel₀ _ hb]
  ring

end J2.Split360.Nine
