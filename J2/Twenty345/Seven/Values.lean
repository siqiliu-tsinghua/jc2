module

public import J2.Twenty345.Seven.Lift

/-! # Two nonzero affine residues in the last cluster -/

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
theorem hit (h : Patch s x m u) (hs : Cluster s m) (hu : u ∣ 7)
    (hb : B.natDegree ≤ 1) (hp : B.map (residue A) ≠ 0) :
    ∃ i ∈ fibre s m 3, (B.map (residue A)).eval (red x i) ≠ 0 := by
  by_contra! hn
  apply hp
  apply eq_zero_of_dvd_of_natDegree_lt (sites_dvd (x := red x)
    (fun i hi j hj hij => isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (fun he =>
      hij (isolated h hu (mem_fibre.mp hi).1 (mem_fibre.mp hi).2 (mem_fibre.mp hj).1 he)))) hn)
  rw [sites_degree]
  exact natDegree_map_le.trans_lt (hb.trans_lt (lt_of_lt_of_le (by decide) hs.lower))

omit [CharP (ResidueField A) 7] in
theorem nonzero (h : Patch s x m u) (hu : u ∣ 7) (hi : i ∈ fibre s m 3) :
    (part s (red x) m 0).eval (red x i) ≠ 0 := by
  rw [part,sites,eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  rw [eval_sub,eval_X,eval_C,sub_ne_zero]
  intro he
  obtain ⟨hi,hm⟩ := mem_fibre.mp hi
  obtain ⟨hj,hn⟩ := mem_fibre.mp hj
  have := isolated h hu hi hm hj he
  subst j
  omega

theorem proportional (h : Patch s x m u) (hs : Cluster s m) (hu : u ∣ 7)
    (l : Law s x m B) (hb : B.natDegree ≤ 1)
    (hz : part s (red x) m 0 ^ 2 = part s (red x) m 1*(X-C z)^7) :
    ∃ e : ResidueField A, e ≠ 0 ∧ ∀ i ∈ fibre s m 3,
      (B.map (residue A)).eval (red x i) = e*(red x i-z) := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hx (i : ι) (hi : i ∈ fibre s m 3) : red x i-z ≠ 0 := by
    have hh := congrArg (eval (red x i)) hz
    rw [eval_pow,eval_mul,eval_pow,eval_sub,eval_X,eval_C] at hh
    exact fun he => pow_ne_zero 2 (nonzero h hu hi)
      (by rw [hh,he,zero_pow (by decide),mul_zero])
  obtain ⟨j,hj,hn⟩ := hit h hs hu hb l.primitive
  refine ⟨_,div_ne_zero hn (hx j hj),?_⟩
  intro i hi
  rw [div_mul_eq_mul_div,eq_div_iff (hx j hj)]
  obtain ⟨H,_,⟨b,hb',hH⟩,_,hv⟩ := l.values
  obtain ⟨hi,hm⟩ := mem_fibre.mp hi
  obtain ⟨hj,hj'⟩ := mem_fibre.mp hj
  have he := congrArg (residue A) ((hv i hi hm).trans (hv j hj hj').symm)
  simp only [map_mul,map_pow,phase,product_map,← eval_map_apply,hH,eval_C] at he
  replace he := mul_right_cancel₀ hb' he
  have ht := phase_gap hs.toSmall hz hi hm
  have hs' := phase_gap hs.toSmall hz hj hj'
  rw [same_gap h hi hm hj hj'] at ht
  have hi' := unit_at h hu hi hm
  rw [← residue_ne_zero_iff_isUnit,phase,product_map] at hi'
  apply frobenius_inj (ResidueField A) 7
  rw [frobenius_def,frobenius_def,mul_pow,mul_pow]
  apply mul_left_cancel₀ hi'
  change (B.map (residue A)).eval (red x i)^7*phase s (red x) m i =
    (B.map (residue A)).eval (red x j)^7*phase s (red x) m j at he
  change phase s (red x) m i * (_ * _) = phase s (red x) m i * (_ * _)
  linear_combination (red x j-z)^7*he -
    (B.map (residue A)).eval (red x j)^7*(ht - hs')

end J2.Twenty345.Seven
