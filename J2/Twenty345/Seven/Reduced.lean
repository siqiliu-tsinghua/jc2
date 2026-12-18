module

public import J2.Twenty345.Seven.Values

/-! # At least five complementary nodes collide at the same seven-adic point -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Seven
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

variable {ι K : Type*} [Field K] {s t : Finset ι} {m : ι → ℕ}
    {A : ValuationSubring K} {x y : ι → A} {u v a d : A} {z : ResidueField A} {i : ι}
variable {B : Polynomial A} [CharP (ResidueField A) 7]
variable {U : Polynomial A}

theorem compare (h : Patch s x m u) (hs : Cluster s m) (hu : u ∣ 7)
    (l : Law s x m B) (hb : B.natDegree ≤ 1) (p : Align s x m B U) (hd : U.natDegree ≤ 1)
    (hz : part s (red x) m 0 ^ 2 = part s (red x) m 1*(X-C z)^7) :
    ∃ c : ResidueField A, c ≠ 0 ∧ ∀ i ∈ fibre s m 3, (part s (red x) m 0).eval (red x i) =
      c*(red x i-z)^5*(U.map (residue A)).eval (red x i) := by
  obtain ⟨e,he,hE⟩ := proportional h hs hu l hb hz
  obtain ⟨j,hj,hj'⟩ := hit h hs hu hd p.primitive
  have hG := nonzero h hu hj
  have hy : red x j-z ≠ 0 := by
    have hh := congrArg (eval (red x j)) hz
    rw [eval_pow,eval_mul,eval_pow,eval_sub,eval_X,eval_C] at hh
    exact fun ht => pow_ne_zero 2 hG (by rw [hh,ht,zero_pow (by decide),mul_zero])
  refine ⟨_,div_ne_zero hG (mul_ne_zero (pow_ne_zero 5 hy) hj'),?_⟩
  obtain ⟨H,⟨b,hb',hH⟩,hv⟩ := p.eqn
  intro i hi
  have hh := congrArg (residue A) (hv i hi j hj)
  simp only [map_mul,map_pow,← eval_map_apply,part_map,hH,eval_C] at hh
  simp only [red,Function.comp_apply] at hE
  rw [hE _ hi,hE _ hj] at hh
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,eq_div_iff (mul_ne_zero (pow_ne_zero 5 hy) hj')]
  apply mul_left_cancel₀ (mul_ne_zero hb' (pow_ne_zero 5 he))
  simp only [red,Function.comp_apply]
  linear_combination hh

variable {F : Type*} [Field F] {w : ι → F} {r : F}

theorem outside (hz : r ∈ s.image w)
    (hc : num (fibre s w r) m 1 + 7 = 2*num (fibre s w r) m 0) :
    ∃ H : F[X], part s w m 0 = (X-C r)^4*H ∧ H.natDegree+4 = num s m 0 ∧
      (num (fibre s w r) m 0 = 4 → H.eval r ≠ 0) := by
  let G := ∏ y ∈ (s.image w).erase r, (X-C y)^num (fibre s w y) m 0
  have hg : G.eval r ≠ 0 := by
    unfold G
    rw [eval_prod]
    refine Finset.prod_ne_zero_iff.mpr (fun j hj => ?_)
    rw [eval_pow,eval_sub,eval_X,eval_C]
    exact pow_ne_zero _ (sub_ne_zero.mpr (Finset.mem_erase.mp hj).1.symm)
  let H := (X-C r)^(num (fibre s w r) m 0-4)*G
  have he : part s w m 0 = (X-C r)^4*H := by
    unfold H G
    rw [part_prod,← Finset.mul_prod_erase _ _ hz,← mul_assoc,← pow_add]
    rw [show 4+(num (fibre s w r) m 0-4) = num (fibre s w r) m 0 by omega]
  refine ⟨H,he,?_,fun hj => by simpa [H,hj] using hg⟩
  have hn : H ≠ 0 := right_ne_zero_of_mul (he.symm.trans_ne (part_monic ..).ne_zero)
  rw [← part_degree s w m 0,he,natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero r)) hn,
    natDegree_pow,natDegree_X_sub_C]
  omega

end J2.Twenty345.Seven
