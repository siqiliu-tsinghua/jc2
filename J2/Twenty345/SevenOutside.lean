module

public import J2.Twenty345.FifthMoment
public import J2.Twenty345.FourUnit

/-! # The complementary derivative for a seven-site fibre of mass fifteen -/

@[expose] public section
noncomputable section
namespace J2.Twenty345
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

variable {ι K : Type*} [Field K] {s t : Finset ι} {m : ι → ℕ}
    {A : ValuationSubring K} {x y : ι → A} {u v a d : A} {z : ResidueField A} {i : ι}
variable {B E : Polynomial A} [CharP (ResidueField A) 5] {g : ℕ}
variable {w : ResidueField A}

omit [CharP (ResidueField A) 5] in
theorem fifth_factor (hd : d ≠ 0) (hs : residue A d = 0) (h : d^6 ∣ 25) :
    d^2 ∣ 5 := by
  rcases ValuationRing.dvd_total (d^2) 5 with h'|h'
  · exact h'
  have he := h.trans (show 25 ∣ (d^2)^2 by
    rw [show (25:A) = 5^2 by norm_num]
    exact pow_dvd_pow_of_dvd h' 2)
  rw [← pow_mul,pow_dvd_pow_iff hd (by rw [← residue_ne_zero_iff_isUnit,hs];simp)] at he
  contradiction

omit [CharP (ResidueField A) 5] in
theorem other_subset (hn : z ≠ w) (ht : t = fibre s (red x) z) :
    fibre s (red x) w ⊆ s \ t := by
  intro j hj
  obtain ⟨hj,he⟩ := mem_fibre.mp hj
  exact Finset.mem_sdiff.mpr ⟨hj,fun hh => hn ((mem_fibre.mp (ht ▸ hh :
    j ∈ fibre s (red x) z)).2.symm.trans he)⟩

theorem Patch.outside_zero (h : Patch s x m u) (hu : ¬u ∣ 5) (hr : t ⊆ s)
    (hc : t.card ≤ 5) (hm : ∑ i ∈ t, m i = 0)
    (hf : ∀ i ∈ t, fibre s (red x) (red x i) ⊆ t) :
    derivative (sites t (red x)) = 0 := by
  rcases t.eq_empty_or_nonempty with h₀|⟨i,hi⟩
  · simp [h₀,sites]
  let q := fibre s (red x) (red x i)
  have hh : q ⊆ t := hf i hi
  have hn : 0 < q.card := Finset.card_pos.mpr ⟨i,mem_fibre.mpr ⟨hr hi,rfl⟩⟩
  have hd : (25:ℤ) ∣ ∑ j ∈ q, sign m j := h.square hu rfl
  have ht := Finset.sum_le_sum_of_subset (f := m) hh
  rw [sum_signed] at hd
  have he := Finset.card_le_card hh
  have hq : q.card = 5 := by omega
  rw [← Finset.eq_of_subset_of_card_le hh (by omega),sites_fibre,hq,derivative_pow,
    CharP.cast_eq_zero _ 5,map_zero,zero_mul,zero_mul]

theorem Patch.outside_seven (h : Patch s x m u) (hu : ¬u ∣ 5) (hc : s.card = 16)
    (hm : ∑ i ∈ s, m i = 20) (ht : t = fibre s (red x) z)
    (ht' : t.card = 7) (he : ∑ i ∈ t, m i = 15) :
    (derivative (sites (s \ t) (red x))).eval z ≠ 0 := by
  have hs : t ⊆ s := ht.symm ▸ fibre_sub _ _ _
  have hs₁ : (s \ t).card = 9 := by rw [Finset.card_sdiff_of_subset hs];omega
  have hs₂ : ∑ i ∈ s \ t, m i = 5 := by have := Finset.sum_sdiff hs (f := m);omega
  obtain ⟨i,hi,hi'⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : (∑ i ∈ s \ t, m i) ≠ 0)
  let w := red x i
  have hw : z ≠ w := fun hx => (Finset.mem_sdiff.mp hi).2
    (ht.symm ▸ mem_fibre.mpr ⟨(Finset.mem_sdiff.mp hi).1,hx.symm⟩)
  let q := fibre s (red x) w
  have hq : q ⊆ s \ t := other_subset hw ht
  have hq' : i ∈ q := mem_fibre.mpr ⟨(Finset.mem_sdiff.mp hi).1,rfl⟩
  have h₁ := Finset.single_le_sum (f := m) (fun j _ => Nat.zero_le _) hq'
  have h₂ := Finset.sum_le_sum_of_subset (f := m) hq
  have h₃ : 5 ∣ ∑ j ∈ q, m j := h.mass (fun e => hu e.dvd) rfl
  have h₄ : (25:ℤ) ∣ ∑ j ∈ q, sign m j := h.square hu rfl
  rw [sum_signed] at h₄
  have h₅ := Finset.card_le_card hq
  have h₆ : q.card = 4 ∨ q.card = 9 := by omega
  have h₇ : derivative (sites ((s \ t) \ q) (red x)) = 0 := by
    refine h.outside_zero hu ((Finset.sdiff_subset).trans Finset.sdiff_subset) ?_ ?_ ?_
    · rw [Finset.card_sdiff_of_subset hq];omega
    · have := Finset.sum_sdiff hq (f := m);omega
    intro j hj k hk
    obtain ⟨hj,hj'⟩ := Finset.mem_sdiff.mp hj
    have hjs := (Finset.mem_sdiff.mp hj).1
    obtain ⟨hk,he⟩ := mem_fibre.mp hk
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_sdiff.mpr ⟨hk,?_⟩,fun hx => hj' (mem_fibre.mpr ⟨hjs,
      he.symm.trans (mem_fibre.mp hx).2⟩)⟩
    rw [ht] at hj ⊢
    exact fun hx => (Finset.mem_sdiff.mp hj).2 (mem_fibre.mpr
      ⟨hjs,he.symm.trans (mem_fibre.mp hx).2⟩)
  have hh : (sites ((s \ t) \ q) (red x)).eval z ≠ 0 := by
    rw [sites,eval_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    obtain ⟨hj,hj'⟩ := Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hj).1
    rw [eval_sub,eval_X,eval_C,sub_ne_zero]
    exact fun e => hj' (ht.symm ▸ mem_fibre.mpr ⟨hj,e.symm⟩)
  have hl : ((q.card:ℕ):ResidueField A) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff _ 5];omega
  rw [← sites_sdiff _ hq,derivative_mul,h₇,zero_mul,zero_add,eval_mul]
  apply mul_ne_zero hh
  rw [sites_fibre,derivative_pow,derivative_sub,derivative_X,derivative_C,sub_zero,mul_one,
    eval_mul,eval_C,eval_pow,eval_sub,eval_X,eval_C]
  exact mul_ne_zero hl (pow_ne_zero _ (sub_ne_zero.mpr hw))

end J2.Twenty345
