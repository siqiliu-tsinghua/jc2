module

public import J2.ClockReduction.Prime

/-! # Normalizing a finite set of positions by its diameter -/

@[expose] public section
noncomputable section
namespace J2.ClockReduction
open Polynomial IsLocalRing

open scoped Classical

variable {K ι : Type*} [Field K] {s : Finset ι} {x : ι → K} {w : ι → ℤ}
    {A : ValuationSubring K} {c : K}

theorem normalize (A : ValuationSubring K) (hs : 1 < s.card) (hx : Set.InjOn x s) :
    ∃ i ∈ s, ∃ j ∈ s, ∃ y : ι → A, x j-x i ≠ 0 ∧ Spread s (red y) ∧
      ∀ k ∈ s, x k = x i+(x j-x i)*A.subtype (y k) := by
  obtain ⟨i,hi,k,hk,hn⟩ := Finset.one_lt_card.mp hs
  obtain ⟨j,hj,hmax⟩ := s.exists_max_image (fun l => A.valuation (x l-x i)) ⟨i,hi⟩
  have hd : x j-x i ≠ 0 := A.valuation.pos_iff.mp (lt_of_lt_of_le
    (A.valuation.pos_iff.mpr (sub_ne_zero.mpr (fun h => hn (hx hi hk h.symm)))) (hmax k hk))
  choose! y hy using fun l (hl : l ∈ s) => (A.valuation_le_iff (x l-x i) (x j-x i)).mp (hmax l hl)
  have h₀ : y i = 0 := by
    apply A.subtype_injective
    apply mul_right_cancel₀ hd
    rw [map_zero,zero_mul]
    exact (hy i hi).trans (sub_self _)
  have h₁ : y j = 1 := by
    apply A.subtype_injective
    apply mul_right_cancel₀ hd
    rw [map_one,one_mul]
    exact hy j hj
  refine ⟨i,hi,j,hj,y,hd,⟨i,hi,j,hj,by simp [red,h₀,h₁]⟩,fun l hl => ?_⟩
  rw [mul_comm,← sub_eq_iff_eq_add',← hy l hl]
  rfl

theorem Signed.normalize (h : Signed s x w c (C 1)) (hc : c ≠ 0)
    (A : ValuationSubring K) (hs : 1 < s.card) (hx : Set.InjOn x s) :
    ∃ (y : ι → A) (a d : K) (r : A), d ≠ 0 ∧ (∀ i ∈ s, x i = a+d*A.subtype (y i)) ∧
      r ≠ 0 ∧ Set.InjOn y s ∧ Spread s (red y) ∧ Signed s y w r (C 1) := by
  obtain ⟨i,hi,j,_,y,hd,hy,he⟩ := ClockReduction.normalize A hs hx
  let r := (w i:A)*gap s y i
  have hv (k : ι) (hk : k ∈ s) :
      A.subtype ((w k:A)*gap s y k) * (x j-x i)^(s.card-1) = c := by
    rw [map_mul,map_intCast,gap_map,mul_assoc,mul_comm (gap ..),← gap_affine hk x
      (A.subtype ∘ y) (x i) (x j-x i) he,h _ hk,eval_C,mul_one]
  have hr : r ≠ 0 := by
    intro hz
    have hh := hv i hi
    rw [show (w i:A)*gap s y i = 0 from hz,map_zero,zero_mul] at hh
    exact hc hh.symm
  refine ⟨y,x i,x j-x i,r,hd,he,hr,?_,hy,fun k hk => ?_⟩
  · intro k hk l hl hkl
    apply hx hk hl
    rw [he k hk,he l hl,hkl]
  rw [eval_C,mul_one]
  exact A.subtype_injective (mul_right_cancel₀ (pow_ne_zero (s.card-1) hd)
    ((hv k hk).trans (hv i hi).symm))

theorem shrink {y : ι → A} {b : ResidueField A} (hs : 1 < s.card)
    (hi : Set.InjOn y s) (he : ∀ i ∈ s, red y i = b) :
    ∃ (z : ι → A) (a d : A), residue A a = b ∧ d ≠ 0 ∧ residue A d = 0 ∧
      Spread s (red z) ∧ ∀ i ∈ s, y i = a+d*z i := by
  obtain ⟨i,hi',j,hj,z,hd,hz,h⟩ := normalize A hs
    (x := A.subtype ∘ y) (fun _ hf _ ht hh => hi hf ht (A.subtype_injective hh))
  refine ⟨z,y i,y j-y i,he i hi',fun h => hd (by simp [Function.comp_apply,
      sub_eq_zero.mp h]),?_,hz,fun k hk => ?_⟩
  · rw [map_sub,show residue A (y j) = b from he j hj,show residue A (y i) = b from he i hi',
      sub_self]
  apply A.subtype_injective
  rw [map_add,map_mul,map_sub]
  exact h k hk

end J2.ClockReduction
