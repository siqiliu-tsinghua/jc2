module

public import J2.GD.Jet.Moments

/-! # Equal multiplicities at saturation force a larger rotation group -/

@[expose] public section
noncomputable section
open Polynomial
open scoped Classical
namespace J2.GD

variable {K : Type*} [Field K] [CharZero K] {m n k p e r : ℕ}
  {f S L κ : Polynomial K} {c : K}

theorem radial_gap (hf : f.Monic) (hd : f.natDegree = k) (hk : 0 < k)
    (h : X^k ∣ radial f.reverse) : f = X^k+C (f.eval 0) := by
  have he : X^k ∣ f.reverse-(X^k).reverse := by
    rw [reverse_pow,show (X:Polynomial K).reverse = 1 by rw [reverse,natDegree_X,reflect_one_X],
      one_pow]
    apply X_pow_dvd_iff.mpr
    intro j hj
    rw [coeff_sub]
    by_cases hz : j = 0
    · rw [hz,coeff_zero_reverse,hf.leadingCoeff,coeff_one_zero,sub_self]
    have hh := X_pow_dvd_iff.mp h j hj
    rw [radial_coeff] at hh
    rw [coeff_one,ite_eq_right hz,sub_zero]
    exact (mul_eq_zero.mp hh).resolve_left (Nat.cast_ne_zero.mpr hz)
  have hh := (reverse_constant hd (natDegree_X_pow _)).mp he
  rw [eval_pow,eval_X,zero_pow hk.ne',sub_zero,sub_eq_iff_eq_add] at hh
  exact hh

theorem Moments.equal (h : Moments m n k L)
    (hr : ∀ z, L.IsRoot z → L.rootMultiplicity z = r) (hn : m*r ≠ n)
    (hl : L ≠ 0) (hs : L.roots.toFinset.card = k) (hk : 0 < k) :
    rad L = X^k+C ((rad L).eval 0) := by
  let A := ∑ a ∈ L.roots.toFinset, pole k a
  have he : (∑ a ∈ L.roots.toFinset, (L.rootMultiplicity a:Polynomial K)*pole k a) =
      (r:Polynomial K)*A := by
    rw [show A = ∑ a ∈ L.roots.toFinset, pole k a from rfl,Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a ha => ?_)
    rw [hr a ((mem_roots hl).mp (Multiset.mem_toFinset.mp ha))]
  have hh := moments_iff.mp h
  rw [he,← mul_assoc,← sub_mul,← Nat.cast_mul] at hh
  have hz : ((↑(m*r:ℕ):Polynomial K)-n).eval 0 ≠ 0 := by
    rw [eval_sub,eval_natCast,eval_natCast]
    exact sub_ne_zero.mpr (by exact_mod_cast hn)
  have h₁ := (xpow_cancel hz).mp hh
  have h₂ : X^k ∣ radial (rad L).reverse+A*(rad L).reverse := log_distinct L k
  apply radial_gap (rad_monic L) (by rw [rad_degree,hs]) hk
  simpa using dvd_sub h₂ (dvd_mul_of_dvd_left h₁ (rad L).reverse)

theorem OrbitPart.equal [IsAlgClosed K] (h : OrbitPart m n p k f κ) (ho : Orbits f L p e)
    (hp : 1 < p) (hl : 0 < L.natDegree) (hL : L.Monic) (hs : L.roots.toFinset.card = k)
    (hr : ∀ z, L.IsRoot z → L.rootMultiplicity z = r) (he : Clock m n f S c) :
    ∃ b : K, b ≠ 0 ∧ rad L = X^k-C b := by
  have hh := ((h.moment_test ho hp hl hL hs he.pos he.source).mp ⟨S,he⟩).1
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_root L (degree_ne_of_natDegree_ne hl.ne')
  obtain ⟨z,_,hz⟩ := ho.realize a (fun h₀ => ho.nz (by rw [h₀] at ha; exact ha))
  have hn := he.no_resonance z
  rw [hz,hr a ha] at hn
  have hk := rad_pos hl
  rw [rad_degree,hs] at hk
  refine ⟨-((rad L).eval 0),neg_ne_zero.mpr ?_,?_⟩
  · rw [rad,eval_prod]
    refine Finset.prod_ne_zero_iff.mpr (fun a ha => ?_)
    rw [eval_sub,eval_X,eval_C,zero_sub,neg_ne_zero]
    intro h₀
    subst a
    exact ho.nz ((mem_roots ho.ne).mp (Multiset.mem_toFinset.mp ha))
  rw [map_neg,sub_neg_eq_add]
  exact hh.equal hr hn ho.ne hs hk

end J2.GD
