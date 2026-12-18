module

public import J2.Twenty345.Five.Square

/-! # Fewer than five complementary sites exclude every double root -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Five
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

variable {ι K : Type*} [Field K] {s t : Finset ι} {m : ι → ℕ}
    {A : ValuationSubring K} {x y : ι → A} {u v a d : A} {z : ResidueField A} {i : ι}
variable {w : ResidueField A} {j : ℕ} {B : Polynomial A}
variable [CharP (ResidueField A) 5]

theorem Centers.short (p : Centers s x m z w j) (h : Patch s x m u)
    (l : Law s x m B) (hb : B.natDegree ≤ 1) (hu : u ∣ 5) (hg : num s m 0 < 5) :
    j = 0 ∧ num s m 0 ≤ B.natDegree := by
  obtain ⟨E,hd,he⟩ := p.square h l hb hu
  have hh := sub_eq_zero.mp (eq_zero_of_dvd_of_natDegree_lt he (by
    apply (natDegree_sub_le ..).trans_lt
    rw [part_degree,natDegree_pow,natDegree_X_sub_C,mul_one]
    exact max_lt hg (natDegree_mul_le.trans_lt (by
      rw [natDegree_pow,natDegree_X_sub_C,mul_one]
      have := p.bound;omega))))
  have hj : j = 0 := by
    by_contra hn
    apply part_nonzero p.right.extra
    rw [hh,eval_mul,eval_pow,eval_sub,eval_X,eval_C,sub_self,zero_pow hn,mul_zero]
  rw [hj,pow_zero,mul_one] at hh
  exact ⟨hj,by rw [← part_degree s (red x) m 0,hh]; exact hd⟩

theorem after_short (h : Patch s x m u) (l : Law s x m B) (hb : B.natDegree ≤ 1)
    (hs : Five s m) (hc : s.card = 16) :
    (num s m 2 = 0 ∧ (B.natDegree = 1 ∨ ∃ t ⊆ s, ∃ y : ι → A, ∃ v E z w,
      Patch t y m v ∧ Law t y m E ∧ Centers t y m z w 0 ∧
      E.natDegree = 0 ∧ v ∣ 5 ∧ num t m 0 = 0)) ∨
    (∃ y : ι → A, ∃ v E z w, Patch s y m v ∧ Law s y m E ∧
      Centers s y m z w (num s m 2) ∧ E.natDegree = B.natDegree ∧ v ∣ 5) := by
  obtain ⟨t,ht,y,v,E,p,l',hs',he,h₂,ht',hv⟩ := h.five_flat l hb hs hc
  obtain ⟨q,hq,y',v',E',z,w,p',l'',hw,he',hd,hq'⟩ :=
    select p l' (he.le.trans hb) hv hs'
  have hf := he'.trans he
  have hn := hw.size
  have hk := hw.bound
  rw [h₂] at hw
  by_cases hq₀ : num q m 0 < 5
  · obtain ⟨hh,hh'⟩ := hw.short p' l'' (hf.le.trans hb) hd hq₀
    rw [hh] at hw
    refine .inl ⟨hh,?_⟩
    by_cases h' : B.natDegree = 1
    · exact .inl h'
    exact .inr ⟨q,hq.trans ht,y',v',E',z,w,p',l'',hw,by omega,hd,by omega⟩
  have hx : q = t := hq'.resolve_right (by omega)
  subst q
  have ht₀ : t = s := Finset.eq_of_subset_of_card_le ht (by omega)
  subst t
  exact .inr ⟨y',v',E',z,w,p',l'',hw,hf,hd⟩

end J2.Twenty345.Five
