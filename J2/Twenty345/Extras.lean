module

public import J2.Twenty345.SinglePhase

/-! # The first nonzero digit of a signed clock at scale five -/

@[expose] public section
noncomputable section
namespace J2.Twenty345
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

variable {ι K : Type*} [Field K] {s t : Finset ι} {m : ι → ℕ}
    {A : ValuationSubring K} {x y : ι → A} {u v a d : A} {z : ResidueField A} {i : ι}

structure Reduced (s : Finset ι) (y : ι → K) (m : ι → ℕ) (r : K) : Prop where
  nonzero : r ≠ 0
  gap : ∀ i ∈ s, m i = 0 → gap s y i = -r
  pole : ∀ z ∈ s.image y, ∀ n : ℤ, ∑ i ∈ fibre s y z, sign m i = 5*n →
    let t := fibre s y z
    ∃ U : Polynomial K, U.natDegree < t.card ∧ U.coeff (t.card-1) = (n : K) ∧
      sites t y ∣ U*sites (s \ t) y - C r

theorem Patch.reduce (h : Patch s x m u) (hu : u ∣ 5) (hg : 0 < num s m 0) :
    ∃ r, Reduced s (red x) m r := by
  obtain ⟨k,hk⟩ := h.five_dvd hg
  have hp : (5:A) ≠ 0 := left_ne_zero_of_mul (hk.symm.trans_ne h.ne)
  have hn : residue A k ≠ 0 := by
    rw [residue_ne_zero_iff_isUnit,isUnit_iff_dvd_one]
    apply (mul_dvd_mul_iff_left hp).mp
    rwa [← hk,mul_one]
  obtain ⟨P,⟨b,hb,hb'⟩,hs⟩ := h.clock
  refine ⟨_,mul_ne_zero hn hb,?_,?_⟩
  · intro i hi hm
    have he := hs i hi
    norm_num [sign,hm,hk] at he
    have hh : gap s x i = -(k*P.eval (x i)) := by
      apply mul_left_cancel₀ hp
      linear_combination -he
    simpa only [map_neg,map_mul,gap_map,← eval_map_apply,hb',eval_C,red] using congrArg (residue A) hh
  intro z hz n hm
  obtain ⟨V,hd,_,he,hv,_⟩ := hs.restrict h.distinct hb' hb hz
  have hn' : k*V.coeff ((fibre s (red x) z).card-1) = (n:A) := by
    rw [hm,hk,Int.cast_mul,Int.cast_ofNat,mul_assoc] at he
    exact mul_left_cancel₀ hp he.symm
  refine ⟨C (residue A k)*V.map (residue A),
    ((natDegree_C_mul_le _ _).trans natDegree_map_le).trans_lt hd,?_,?_⟩
  · rw [coeff_C_mul,coeff_map,← map_mul,hn',map_intCast]
  rw [mul_assoc,map_mul,← mul_sub]
  exact dvd_mul_of_dvd_right hv _

theorem Patch.extra_dvd (h : Patch s x m u) (hu : u ∣ 5)
    {r : ResidueField A} (p : Reduced s (red x) m r)
    {W : Polynomial (ResidueField A)} (hw : sites s (red x) = W*part s (red x) m 0) :
    let G := part s (red x) m 0
    G ∣ derivative G*W+C r := by
  apply sites_dvd
  · intro i hi j hj hij
    have hh := h.extra_gap hu (mem_fibre.mp hj).1 (mem_fibre.mp hj).2 (mem_fibre.mp hi).1 hij
    simpa only [map_sub,red,Function.comp_apply] using hh.map (residue A)
  intro i hi
  have hh := p.gap i (mem_fibre.mp hi).1 (mem_fibre.mp hi).2
  rw [← sites_derivative (red x) (mem_fibre.mp hi).1,hw,derivative_mul,eval_add,eval_mul,
    show (part s (red x) m 0).eval (red x i) = 0 from sites_eval _ hi,
    mul_zero,zero_add,eval_mul,mul_comm] at hh
  rw [eval_add,eval_mul,eval_C,hh,neg_add_cancel]

end J2.Twenty345
