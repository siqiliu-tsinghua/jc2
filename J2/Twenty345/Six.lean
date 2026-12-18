module

public import J2.Twenty345.Positive
public import J2.Twenty345.SixDeep

/-! # Exclusion of six triple roots in the degree twenty column -/

@[expose] public section
noncomputable section
namespace J2.Twenty345
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

variable {ι K : Type*} [Field K] {s t : Finset ι} {m : ι → ℕ}
    {A : ValuationSubring K} {x y : ι → A} {u v a d : A} {z : ResidueField A} {i : ι}
variable {B : Polynomial A}

theorem Patch.six [CharP (ResidueField A) 5] (h : Patch s x m u)
    (l : Law s x m B) (hb : B.natDegree ≤ 2) (hs : Shape s m 6 0 2 8) : False := by
  by_cases hu : u ∣ 5
  · exact h.six_flat l hs hb hu
  have hc : s.card = 16 := shape_card hs
  have he : (∑ i ∈ s, m i) = 20 := shape_total hs
  obtain ⟨z,ht⟩ := h.deep_shape hc he hu
  let t := fibre s (red x) z
  have hd : t ⊆ s := fibre_sub _ _ _
  have hv : ∀ i ∈ t, m i ≤ 3 := fun i hi => hs.upper i (hd hi)
  have h₁ := (num_sub m hd 1).trans hs.singles.le
  have h₂ := (num_sub m hd 2).trans hs.doubles.le
  have h₃ := (num_sub m hd 3).trans hs.triples.le
  have hk := counts hv
  change (t.card = 7 ∧ (∑ i ∈ t, m i) = 15) ∨ (t.card = 11 ∧ (∑ i ∈ t, m i) = 20) at ht
  rcases ht with ht|ht
  · exact h.six_deep l hb hs (t := t) (z := z) rfl ⟨hv,by omega,by omega,by omega,by omega⟩ hu
  have hp : Shape t m 6 0 2 3 := ⟨hv,by omega,by omega,by omega,by omega⟩
  obtain ⟨y,a,d,v,f,he',p⟩ := h.down (t := t) (z := z) rfl (by omega)
  obtain ⟨r,E,g,l'⟩ := l.down rfl f (by rw [hp.triples]; decide)
  exact p.six_flat l' hp ((g.degree f.ne).le.trans hb)
    (p.eleven ht.1 (h.square_scale hu (.inr hc)) he' f.small)

theorem Column.six [CharZero K] [IsAlgClosed K] {S : Finset K} {M : K → ℕ}
    {f P : K[X]} {u₀ c₀ : K} (h : Column f S M u₀ c₀ P) (hs : Shape S M 6 0 2 8) : False := by
  obtain ⟨A,hA⟩ := Good.over_prime K (by decide : Nat.Prime 5)
  obtain ⟨x,u,B,hx,hl,he⟩ := h.patch A
  exact hx.six hl (he.le.trans h.bounds.2.2.2) hs

end J2.Twenty345
