module

public import J2.Poles.Forced

/-! # Recognizing a monic polynomial with two remaining simple roots -/

@[expose] public section
noncomputable section
namespace J2.Poles
open Polynomial

variable {K : Type*} [Field K] {f S : Polynomial K} {w t : K}

theorem three_roots {m : ℕ} (hf : f.Monic) (hd : f.natDegree = m+2)
    (h₀ : f.rootMultiplicity 0 = 1) (hw : f.rootMultiplicity w = m) (hn : w ≠ 0) :
    ∃ t : K, t ≠ 0 ∧ t ≠ w ∧ f = (X-C w)^m*(X*(X-C t)) := by
  obtain ⟨g,hg,hgn⟩ := order_factor hf.ne_zero w
  rw [hw] at hg
  have hm := (monic_X_sub_C w).pow m
  have gm := hm.of_mul_monic_left (show (_*g).Monic by rwa [← hg])
  rw [hg,hm.natDegree_mul gm,natDegree_pow,natDegree_X_sub_C] at hd
  have hp : ((X-C w)^m).rootMultiplicity (0:K) = 0 :=
    rootMultiplicity_eq_zero (by simp [hn])
  rw [hg,rootMultiplicity_mul (mul_ne_zero hm.ne_zero gm.ne_zero),hp,zero_add] at h₀
  obtain ⟨l,hl,hln⟩ := order_factor gm.ne_zero 0
  rw [h₀,map_zero,sub_zero,pow_one] at hl
  have lm := monic_X.of_mul_monic_left (show (_*l).Monic by rwa [← hl])
  rw [hl,monic_X.natDegree_mul lm,natDegree_X] at hd
  let t := -l.coeff 0
  have he : l = X-C t := by rw [show t = _ from rfl,map_neg,sub_neg_eq_add,← lm.eq_X_add_C (by omega)]
  rw [he] at hl hln
  rw [hl] at hgn
  exact ⟨t,by simpa using hln,fun ht => hgn (by simp [ht]),by rw [hg,hl]⟩

theorem pair_roots {m n : ℕ} (hf : f.Monic) (hd : f.natDegree = m+n)
    (ht : f.rootMultiplicity t = m) (hw : f.rootMultiplicity w = n) (hn : t ≠ w) :
    f = (X-C t)^m*(X-C w)^n := by
  have hm := (monic_X_sub_C t).pow m
  have hn' := (monic_X_sub_C w).pow n
  have hc := Residue.coprime_linear (z := t) (v := X-C w) (by simp [sub_ne_zero.mpr hn])
  exact eq_of_monic_of_dvd_of_natDegree_le (hm.mul hn') hf
    (hc.pow.mul_dvd ((le_rootMultiplicity_iff hf.ne_zero).mp ht.ge)
      ((le_rootMultiplicity_iff hf.ne_zero).mp hw.ge)) (by rw [hm.natDegree_mul hn',hd]; simp)

end J2.Poles
