module

public import J2.Twenty345.ThreeDoubles

/-! # Only the 4, 2, 4 profile can split into two balanced halves -/

@[expose] public section
noncomputable section
namespace J2.Twenty345
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

variable {ι K : Type*} [Field K] {s t : Finset ι} {m : ι → ℕ}
    {A : ValuationSubring K} {x y : ι → A} {u v a d : A} {z : ResidueField A} {i : ι}
variable {B : Polynomial A}

/-- In the remaining case the number of complementary sites records
whether no descent, a descent through eleven sites, or a final isolated
contraction was used. -/
structure Halves (s : Finset ι) (x : ι → A) (m : ι → ℕ) (u : A) (B : Polynomial A) : Prop where
  patch : Patch s x m u
  law : Law s x m B
  fixed : B.natDegree = 0
  scale : u ∣ 5
  split : Balanced s x m
  shape : Shape s m 4 2 4 (num s m 0)
  extra : num s m 0 = 0 ∨ num s m 0 = 1 ∨ num s m 0 = 6

theorem Patch.four [CharP (ResidueField A) 5] (h : Patch s x m u)
    (l : Law s x m B) (hb : B.natDegree = 0)
    (hc : s.card = 16) (he : ∑ i ∈ s, m i = 20)
    (hn : num s m 3 = 4) (h₂ : num s m 2 ≤ 3) (h₁ : num s m 1 ≤ 4) :
    ∃ t ⊆ s, ∃ y : ι → A, ∃ v E, Halves t y m v E := by
  have hh := counts h.upper
  have hs : Large s m := ⟨by omega,hn.le,by omega,h₁,by omega,.inr he⟩
  by_cases hu : u ∣ 5
  · obtain ⟨t,ht,y,v,E,p,l',hb',hv,hw,hs',hg⟩ := h.minimal l hb hs hu
    refine ⟨t,ht,y,v,E,p,l',hb',hv,hw,hs',?_⟩
    rcases hg with hg|rfl
    · exact .inl hg
    have := shape_card hs'
    omega
  obtain ⟨z,ht⟩ := h.deep_shape hc he hu
  let t := fibre s (red x) z
  have hd : t ⊆ s := fibre_sub _ _ _
  change (t.card = 7 ∧ (∑ i ∈ t, m i) = 15) ∨ (t.card = 11 ∧ (∑ i ∈ t, m i) = 20) at ht
  rcases ht with ht|ht
  · exact (h.seven_large l hb hc he hn h₂ h₁ hu (z := z) (t := t) rfl ht.1 ht.2).elim
  obtain ⟨y,a,d,v,f,he',p⟩ := h.down (t := t) (z := z) rfl (by omega)
  have hm (k : ℕ) (hk : 0 < k) := same_mass hd (ht.2.trans he.symm) hk
  have hs' : Large t m := by
    refine ⟨?_,?_,?_,?_,?_,.inr ht.2⟩ <;>
      simp only [hm 3 (by decide),hm 2 (by decide),hm 1 (by decide)] <;> omega
  obtain ⟨r,E,g,l'⟩ := l.down (t := t) (z := z) rfl f (by have := hs'.lower; omega)
  obtain ⟨q,hq,y',v',E',p',l'',hb',hv,hw,hs'',hg⟩ :=
    p.minimal l' ((g.degree f.ne).trans hb) hs' (p.eleven ht.1 (h.square_scale hu (.inr hc)) he' f.small)
  refine ⟨q,hq.trans hd,y',v',E',p',l'',hb',hv,hw,hs'',?_⟩
  have := shape_card hs''
  have hq' := Finset.card_le_card hq
  omega

theorem Column.three_doubles [CharZero K] [IsAlgClosed K] {S : Finset K} {M : K → ℕ}
    {f P : K[X]} {u₀ c₀ : K} (h : Column f S M u₀ c₀ P) (hs : Shape S M 4 3 2 7) :
    False := by
  obtain ⟨A,hA⟩ := Good.over_prime K (by decide : Nat.Prime 5)
  obtain ⟨x,u,B,hx,hl,he⟩ := h.patch A
  have hd := h.degree
  rw [hs.triples] at hd
  obtain ⟨t,ht,y,v,E,H⟩ := hx.four hl (by omega) h.count h.total hs.triples
    hs.doubles.le (by rw [hs.singles]; decide)
  have hh := num_sub M ht 1
  rw [H.shape.singles,hs.singles] at hh
  contradiction

end J2.Twenty345
