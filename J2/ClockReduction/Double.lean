module

public import J2.ClockReduction.Prime

/-! # Frobenius and nonzero fibre weights for 2p+1 signed positions -/

@[expose] public section
noncomputable section
namespace J2.ClockReduction
open Polynomial IsLocalRing

open scoped Classical

variable {ι F : Type*} [Field F] {s : Finset ι} {x : ι → F} {p : ℕ}

omit [Field F] in
theorem two_fibres {a b : F} (hn : a ≠ b) :
    (fibre s x a).card + (fibre s x b).card ≤ s.card := by
  have hd : Disjoint (fibre s x a) (fibre s x b) := Finset.disjoint_left.mpr
    (fun _ hi hj => hn ((mem_fibre.mp hi).2.symm.trans (mem_fibre.mp hj).2))
  rw [← Finset.card_union_of_disjoint hd]
  exact Finset.card_le_card (Finset.union_subset (fibre_sub _ _ _) (fibre_sub _ _ _))

/-- Put the double zero of the auxiliary polynomial at the only possible
fibre of size greater than p. At every other centre Frobenius suffices. -/
theorem Spread.flat_double [CharP F p] [Fact p.Prime] (hs : Spread s x)
    (hc : s.card = 2*p+1) : FlatTest s x := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨a,ha⟩ : ∃ a : F, ∀ b, b ≠ a → (fibre s x b).card ≤ p := by
    by_cases h : ∀ b, (fibre s x b).card ≤ p
    · exact ⟨0,fun b _ => h b⟩
    push Not at h
    obtain ⟨a,ha⟩ := h
    refine ⟨a,fun b hn => ?_⟩
    have := two_fibres (s := s) (x := x) hn
    omega
  refine ⟨((X-C a)^p)^2,?_,fun z => ?_⟩
  · rw [natDegree_pow,natDegree_pow,natDegree_X_sub_C,hc,mul_one,Nat.add_sub_cancel]
  rw [sites_fibre,eval_pow,eval_pow,eval_sub,eval_X,eval_C,map_pow,map_pow,map_sub]
  by_cases hz : z = a
  · rw [hz,sub_self,zero_pow hp.ne',zero_pow (by decide : 2 ≠ 0),sub_zero,← pow_mul]
    apply pow_dvd_pow
    have := hs.small a
    omega
  apply dvd_trans (pow_dvd_pow (X-C z) (ha z hz))
  rw [sq_sub_sq,sub_pow_char,sub_pow_char,sub_pow_char,sub_sub_sub_cancel_right]
  exact dvd_mul_left _ _

variable {A : Type*} [CommRing A] [IsDomain A] [IsLocalRing A] [CharP (ResidueField A) p]
    [Fact p.Prime] {y : ι → A} {w : ι → ℤ} {c : A}

theorem Signed.double_weight (h : Signed s y w c (C 1)) (hi : Set.InjOn y s)
    (hc : s.card = 2*p+1) {z : ResidueField A} (hz : z ∈ s.image (red y)) :
    (p:ℤ) ∣ ∑ i ∈ fibre s (red y) z, w i := by
  obtain ⟨_,_,_,he,_,_⟩ := h.restrict hi (by rw [Polynomial.map_C,map_one]) one_ne_zero hz
  have hh := h.map (residue A)
  rw [Polynomial.map_C,map_one] at hh
  rw [← CharP.intCast_eq_zero_iff (ResidueField A) p,← map_intCast (residue A),he,
    map_mul,hh.frobenius_mul one_ne_zero (by decide : 0 < 2) hc,zero_mul]

theorem Signed.double_nonzero (h : Signed s y w c (C 1)) (hi : Set.InjOn y s)
    (hs : Spread s (red y)) (hc : s.card = 2*p+1) (hn : c ≠ 0) :
    ∃ z ∈ s.image (red y), ∑ i ∈ fibre s (red y) z, w i ≠ 0 := by
  obtain ⟨z,hz,d,hd,he⟩ := h.unit_of_flat hi
    (by rw [Polynomial.map_C,map_one]) one_ne_zero hs (hs.flat_double hc)
  refine ⟨z,hz,fun h' => ?_⟩
  rw [h',Int.cast_zero] at he
  exact mul_ne_zero hn hd.ne_zero he.symm

end J2.ClockReduction
