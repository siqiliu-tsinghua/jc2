module

public import J2.Twenty345.Seven.Reduced

/-! # In the final cluster all six complementary nodes have the same residue -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Seven
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

variable {ι K : Type*} [Field K] {s t : Finset ι} {m : ι → ℕ}
    {A : ValuationSubring K} {x y : ι → A} {u v a d : A} {z : ResidueField A} {i : ι}
variable {B : Polynomial A} [CharP (ResidueField A) 7]
variable {U : Polynomial A}

omit [CharP (ResidueField A) 7] in
theorem interpolate (h : Patch s x m u) (hs : Cluster s m) (hu : u ∣ 7)
    {P Q : Polynomial (ResidueField A)} (hp : P.natDegree ≤ 2) (hq : Q.natDegree ≤ 2)
    (hh : ∀ i ∈ fibre s m 3, P.eval (red x i) = Q.eval (red x i)) : P = Q := by
  apply sub_eq_zero.mp
  apply eq_zero_of_dvd_of_natDegree_lt (sites_dvd (s := fibre s m 3) (x := red x)
    (fun i hi j hj hij => isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (fun he =>
      hij (isolated h hu (mem_fibre.mp hi).1 (mem_fibre.mp hi).2 (mem_fibre.mp hj).1 he))))
    (fun i hi => by rw [eval_sub,hh i hi,sub_self]))
  rw [sites_degree]
  exact (natDegree_sub_le ..).trans_lt (lt_of_le_of_lt (max_le hp hq) hs.lower)

structure Last (s : Finset ι) (x : ι → A) (m : ι → ℕ) (B U : Polynomial A)
    (z : ResidueField A) : Prop where
  triples : num s m 3 = 5
  allG : part s (red x) m 0 = (X-C z)^6
  allL : part s (red x) m 1 = (X-C z)^5
  base : ∃ e : ResidueField A, e ≠ 0 ∧ B.map (residue A) = C e*(X-C z)
  next : ∃ e : ResidueField A, e ≠ 0 ∧ U.map (residue A) = C e*(X-C z)

theorem last (h : Patch s x m u) (hs : Cluster s m) (hu : u ∣ 7)
    (l : Law s x m B) (hb : B.natDegree ≤ 1) (p : Align s x m B U) (hd : U.natDegree ≤ 1) :
    ∃ z, Last s x m B U z := by
  obtain ⟨z,hz,hc,hp⟩ := power h hs
  obtain ⟨e,he,hE⟩ := proportional h hs hu l hb hp
  obtain ⟨c,hn,hU⟩ := compare h hs hu l hb p hd hp
  obtain ⟨H,hH,hg,hv⟩ := outside hz hc
  have hg' := hs.extra
  have hm : H = C c*(X-C z)*U.map (residue A) := by
    refine interpolate h hs hu (by omega) ?_ ?_
    · exact natDegree_mul_le.trans (Nat.add_le_add ((natDegree_C_mul_le ..).trans
        (natDegree_X_sub_C z).le) (natDegree_map_le.trans hd))
    intro i hi
    have hz' := nonzero h hu hi
    rw [hH,eval_mul,eval_pow,eval_sub,eval_X,eval_C] at hz'
    apply mul_left_cancel₀ (left_ne_zero_of_mul hz')
    specialize hU i hi
    rw [hH,eval_mul,eval_pow,eval_sub,eval_X,eval_C] at hU
    rw [eval_mul,eval_mul,eval_C,eval_sub,eval_X,eval_C]
    linear_combination hU
  let t := fibre s (red x) z
  have hf : num t m 0 ≠ 4 := fun hh => hv hh (by rw [hm];simp)
  have ht : t ⊆ s := fibre_sub _ _ _
  have hj : num t m 3 = 0 := by
    by_contra ha
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero ha)
    obtain ⟨hi,hm'⟩ := mem_fibre.mp hi
    have h₀ := nonzero h hu (mem_fibre.mpr ⟨ht hi,hm'⟩)
    rw [(mem_fibre.mp hi).2,hH] at h₀
    simp at h₀
  have hh := not_eight h hu (t := t) (z := z) rfl
  have hh' := counts (hs.sub ht).upper
  have := (hs.sub ht).double
  have ht' := num_sub m ht 0
  change num t m 1+7 = 2*num t m 0 at hc
  have hv' : num t m 0 = 6 := by omega
  have hn' := hs.count
  have hG := Five.part_same hv' (show num s m 0 = 6 by omega)
  have hL := Five.part_same (show num t m 1 = 5 by omega)
    (show num s m 1 = 5 by have := hs.total;omega)
  refine ⟨z,by omega,hG,hL,⟨e,he,?_⟩,c⁻¹,inv_ne_zero hn,?_⟩
  · exact interpolate h hs hu (natDegree_map_le.trans (by omega))
      ((natDegree_C_mul_le ..).trans (by rw [natDegree_X_sub_C];decide))
      (fun i hi => by rw [hE i hi,eval_mul,eval_C,eval_sub,eval_X,eval_C])
  rw [hG,hm] at hH
  apply mul_left_cancel₀ (mul_ne_zero (C_ne_zero.mpr hn) (pow_ne_zero 5 (X_sub_C_ne_zero z)))
  rw [← mul_assoc,mul_right_comm (C c) _ (C c⁻¹),← map_mul,
    mul_inv_cancel₀ hn,map_one,one_mul]
  linear_combination -hH

end J2.Twenty345.Seven
