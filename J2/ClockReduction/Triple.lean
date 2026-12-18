module

public import J2.ClockReduction.Double

/-! # A test of degree 3p for 3p+1 signed positions -/

@[expose] public section
noncomputable section
namespace J2.ClockReduction
open Polynomial

open scoped Classical

variable {ι F : Type*} [Field F] {s : Finset ι} {x : ι → F} {p : ℕ}

omit [Field F] in
theorem three_fibres {a b c : F} (h : a ≠ b) (g : a ≠ c) (f : b ≠ c) :
    (fibre s x a).card + (fibre s x b).card + (fibre s x c).card ≤ s.card := by
  have hd (u v : F) (hu : u ≠ v) : Disjoint (fibre s x u) (fibre s x v) :=
    Finset.disjoint_left.mpr (fun _ hi hj =>
      hu ((mem_fibre.mp hi).2.symm.trans (mem_fibre.mp hj).2))
  rw [← Finset.card_union_of_disjoint (hd _ _ h),
    ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd _ _ g, hd _ _ f⟩)]
  exact Finset.card_le_card (Finset.union_subset
    (Finset.union_subset (fibre_sub _ _ _) (fibre_sub _ _ _)) (fibre_sub _ _ _))

theorem Spread.flat_triple [CharP F p] [Fact p.Prime] (hs : Spread s x)
    (hc : s.card = 3*p+1) (ht : (2:F) ≠ 0) : FlatTest s x := by
  have side (R : Polynomial F) (hr : R.natDegree = 3)
      (hd : ∀ z, p < (fibre s x z).card →
        (X-C z)^(fibre s x z).card ∣ (R-C (R.eval z))^p) :
      FlatTest s x := by
    refine ⟨R^p,by rw [natDegree_pow,hr,hc,Nat.add_sub_cancel,mul_comm],fun z => ?_⟩
    rw [sites_fibre,eval_pow,map_pow,← sub_pow_char]
    by_cases hz : p < (fibre s x z).card
    · exact hd z hz
    exact dvd_trans (pow_dvd_pow _ (le_of_not_gt hz))
      (pow_dvd_pow_of_dvd (dvd_iff_isRoot.mpr (by simp)) _)
  by_cases ha : ∃ a, p < (fibre s x a).card
  · obtain ⟨a,ha⟩ := ha
    by_cases hb : ∃ b, b ≠ a ∧ p < (fibre s x b).card
    · obtain ⟨b,hn,hb⟩ := hb
      let c := (3*b-a)/2
      let R : F[X] := (X-C a)^2*(X-C c)
      have hv : 2*c = 3*b-a := mul_div_cancel₀ _ ht
      have hw : (2:F[X])*C c = 3*C b-C a := by
        simpa only [map_mul,map_sub,map_ofNat] using congrArg C hv
      refine side R (by
        unfold R
        rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) (X_sub_C_ne_zero _)]
        simp) (fun z hz => ?_)
      have hu := two_fibres (s := s) (x := x) hn
      have hv' : z = a ∨ z = b := by
        by_contra! h
        have := three_fibres (s := s) (x := x) h.1 h.2 hn.symm
        omega
      apply dvd_trans (pow_dvd_pow _ (show (fibre s x z).card ≤ 2*p by
        rcases hv' with rfl|rfl <;> omega))
      rw [pow_mul]
      apply pow_dvd_pow_of_dvd
      rcases hv' with he|he <;> subst z
      · simp [R]
      refine ⟨X+C b-2*C a+C b-C c,?_⟩
      simp only [R,eval_mul,eval_pow,eval_sub,eval_X,eval_C,map_mul,map_pow,map_sub]
      linear_combination (C a-C b)*(X-C b)*hw
    apply side ((X-C a)^3) (by simp)
    intro z hz
    have he : z = a := by_contra fun h => hb ⟨z,h,hz⟩
    rw [he]
    rw [show eval a ((X-C a)^3) = (0:F) by simp,map_zero,sub_zero,← pow_mul]
    exact pow_dvd_pow _ (by have := hs.small a; omega)
  exact side (X^3) (by simp) (fun z hz => False.elim (ha ⟨z,hz⟩))

end J2.ClockReduction
