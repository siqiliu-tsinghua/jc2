module

public import J2.Ninefold.Integral
public import J2.ClockReduction.Good

/-! # Retention of the two degrees at the prime 53 -/

@[expose] public section
noncomputable section
namespace J2.Twenty375
open Polynomial GD Ninefold

namespace Angular

variable {K : Type*} [Field K] {F G D U : K[X]} {c t : K} {i j m p : ℕ}

open ClockReduction IsLocalRing
open scoped Classical

variable {s : Finset K} {a b : K → ℕ} {O : ValuationSubring K}
    {y : K → O} {u : O}

private theorem positive (ho : 0 ∈ s) (hs : s.card = 23)
    (ha : ∑ i ∈ s, a i = 9) (hb : ∑ i ∈ s, b i = 13) (hu : u ≠ 0)
    (h : Signed s y (Ninefold.weight a b 0) u (C 1)) :
    a 0 = 0 ∧ b 0 = 0 := by
  have hm : ∑ i ∈ s.erase 0, 1 ≤ ∑ i ∈ s.erase 0, (a i+b i) := by
    apply Finset.sum_le_sum
    intro i hi
    obtain ⟨hn,hi⟩ := Finset.mem_erase.mp hi
    by_contra! hl
    have hh := h i hi
    simp [Ninefold.weight,hn,show a i = 0 by omega,show b i = 0 by omega,hu.symm] at hh
  have ht := Finset.add_sum_erase s (fun i => a i+b i) ho
  rw [Finset.sum_add_distrib (s := s),ha,hb] at ht
  rw [Finset.sum_const,smul_eq_mul,mul_one,Finset.card_erase_of_mem ho,hs] at hm
  omega

private theorem bound (ha : ∑ i ∈ s, a i = 9) (hb : ∑ i ∈ s, b i = 13)
    {l : Finset K} (hl : l ⊆ s) :
    (∑ i ∈ l, Ninefold.weight a b 0 i).natAbs < 53 := by
  have h₁ : ∑ i ∈ l, a i ≤ 9 := (Finset.sum_le_sum_of_subset hl).trans_eq ha
  have h₂ : ∑ i ∈ l, b i ≤ 13 := (Finset.sum_le_sum_of_subset hl).trans_eq hb
  simp only [Ninefold.weight,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,Finset.sum_ite_eq',← Nat.cast_sum]
  split <;> omega

local instance : Fact (Nat.Prime 53) := ⟨by decide⟩

private theorem separated [CharP (ResidueField O) 53]
    (hs : s.card = 23) (ha : ∑ i ∈ s, a i = 9) (hb : ∑ i ∈ s, b i = 13)
    (hu : u ≠ 0) (hi : Set.InjOn y s) (hy : Spread s (red y))
    (h : Signed s y (Ninefold.weight a b 0) u (C 1)) : Set.InjOn (red y) s := by
  obtain ⟨z,_,w,hw,he⟩ :=
    h.unit hi (by rw [Polynomial.map_C,map_one]) one_ne_zero hy (by omega)
  have hn : residue O u ≠ 0 := by
    intro hz
    let k := ∑ i ∈ fibre s (red y) z, Ninefold.weight a b 0 i
    change (k:O) = _ at he
    have hk : k ≠ 0 := by
      intro h₀
      rw [h₀,Int.cast_zero] at he
      exact mul_ne_zero hu hw.ne_zero he.symm
    have ht : ((53:ℕ):ℤ) ∣ k := by
      rw [← CharP.intCast_eq_zero_iff (ResidueField O) 53,← map_intCast (residue O),
        he,map_mul,hz,zero_mul]
    have hv := Int.natAbs_dvd_natAbs.mpr ht
    rw [Int.natAbs_natCast] at hv
    exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hk))
      (bound ha hb (fibre_sub _ _ _)) hv
  have ht := h.map (residue O)
  rw [Polynomial.map_C,map_one] at ht
  exact ht.injective hn one_ne_zero

private theorem exact_degree (ho : 0 ∈ s) (hy : y 0 = 0)
    (hi : Set.InjOn (red y) s) (ha : a 0 = 0) :
    ((factors s y a).map (residue O)).natDegree = ∑ i ∈ s, a i := by
  rw [factors_map,factors,natDegree_prod]
  · apply Finset.sum_congr rfl
    intro i h
    by_cases he : i = 0
    · simp [he,ha]
    have hn : (residue O ∘ y) i ≠ 0 := by
      intro hh
      exact he (hi h ho (by simpa only [red,Function.comp_apply,hy,map_zero] using hh))
    rw [natDegree_pow,natDegree_sub_eq_right_of_natDegree_lt (by
      rw [natDegree_C_mul hn,natDegree_X,natDegree_one]; decide),natDegree_C_mul hn,
      natDegree_X,mul_one]
  intro i _
  apply pow_ne_zero
  intro he
  have hx := congrArg (eval 0) he
  simp at hx

theorem integral [CharZero K] [IsAlgClosed K] (h : Corner F G c)
    (O : ValuationSubring K) [CharP (ResidueField O) 53] :
    ∃ (d : K) (A B : Polynomial O), d ≠ 0 ∧
      A.map O.subtype = Good.dilate d F ∧ B.map O.subtype = Good.dilate d G ∧
      Model A B ∧ (A.map (residue O)).natDegree = 9 ∧ (B.map (residue O)).natDegree = 13 := by
  obtain ⟨d,s,a,b,y,u,hd,ho,hs,ha,hb,hf,hg,h₀,hu,hi,hy,hh⟩ := h.integral O
  obtain ⟨h₁,h₂⟩ := positive ho hs ha hb hu hh
  have ht := separated hs ha hb hu hi hy hh
  exact ⟨d,_,_,hd,hf,hg,h.model hf hg,(exact_degree ho h₀ ht h₁).trans ha,
    (exact_degree ho h₀ ht h₂).trans hb⟩

end Angular

end J2.Twenty375
