module

public import J2.Eight360.Normalize
public import J2.Eight351.Compare
public import J2.Eight351.Factors

/-! # The balanced clock has no positive fibre modulo seventeen -/

@[expose] public section
noncomputable section
namespace J2.Eight360
open Polynomial Poles Residue
open scoped Classical

open ClockReduction IsLocalRing Eight351.Reduction
open TwoFiftyFive.Triple (num num_sub part part_degree)
open TripleClock (label)
variable {ι : Type*} {s t : Finset ι} {m : ι → ℕ}
variable {K : Type*} [Field K]

theorem reduced [CharP K 17] {d : K} {x : ι → K} (hm : Each s m)
    (hh : num s m 8 = 2) (hs : num s m 1 + 3*num s m 0 = 9)
    (hp : 0 < s.card) (hd : d ≠ 0) (hi : Set.InjOn x s) (he : Signed s x (sign m) d (C 1))
    (hb : Balanced s x m) : False := by
  let M := part s x m 1
  let R := part s x m 0
  have ht : M.natDegree + 3*R.natDegree = 9 := by rw [part_degree,part_degree]; exact hs
  obtain ⟨a,b,hab,hf⟩ := Finset.card_eq_two.mp hh
  have hf' : part s x m 8 = (X-C (x a))*(X-C (x b)) := by
    simp [part,sites,hf,hab]
  have hv := (factored x hm).2.symm.trans (he.numerator_eq hi hp)
  rw [hf'] at hv
  obtain ⟨q,hb⟩ := hb
  have eq (i : ι) (hs : i ∈ ({a,b} : Finset ι)) :
      ∃ k, label k ∧ k*((derivative (part s x m 8)).eval (x i))^3*(M.eval (x i))^2 = q := by
    obtain ⟨hi,ho⟩ := mem_fibre.mp (hf.symm ▸ hs : i ∈ fibre s m 8)
    obtain ⟨k,hk,h₀⟩ := hb i hi ho
    rw [phase_at hm x hi ho,← mul_assoc] at h₀
    exact ⟨k,hk,h₀⟩
  obtain ⟨k,hk,e₁⟩ := eq a (by simp)
  obtain ⟨l,hl,e₂⟩ := eq b (by simp)
  simp [hf',derivative_mul] at e₁ e₂
  exact Small.impossible ht hd hv hk hl (e₁.trans e₂.symm)

variable {A : ValuationSubring K} {x : ι → A} {u : A}

theorem obstruct [CharP (ResidueField A) 17]
    (h : Each s m) (hn : num s m 8 = 2) (hs : ∑ i ∈ s, sign m i = 0)
    (g : Configuration s x (sign m) u 17) (hb : Balanced s (A.subtype ∘ x) m) : False := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  obtain ⟨z,hz,hp⟩ := g.positive hs
  let t := fibre s (red x) z
  have ht : t ⊆ s := fibre_sub _ _ _
  have ht' : 1 < t.card := g.large h.ne hz
  obtain ⟨y,a,d,_,he⟩ := g.resolve ht'
  have hv : 17 ∣ ∑ i ∈ t, sign m i := g.dvd hz
  change 0 < ∑ i ∈ t, sign m i at hp
  rw [(h.mono ht).weight] at hv hp
  have hu := (num_sub m ht 8).trans_eq hn
  obtain ⟨r,hr⟩ := hv
  have hh : num t m 8 = 2 := by omega
  have hl : num t m 1 + 3*num t m 0 = 9 := by omega
  obtain ⟨q,hq,he'⟩ := he.signed
  exact reduced (h.mono ht) hh hl (by omega) hq he.distinct he'
    (descend hb he rfl (by rw [hh]; decide))

theorem clock_false [CharZero K] {v : ι → K} {c : K}
    (h : Each s m) (hn : num s m 8 = 2) (hs : s.card = 18) (ht : ∑ i ∈ s, m i = 27)
    (hc : c ≠ 0) (g : Signed s v (sign m) c (C 1)) (hb : Balanced s v m) : False := by
  obtain ⟨A,hA⟩ := Good.over_prime K (p := 17) (by decide)
  have hw : ∀ i ∈ s, (sign m i).natAbs < 17 := by
    intro i hi
    rcases h i hi with h|h|h <;> rw [sign,h] <;> decide
  have hz : ∑ i ∈ s, sign m i = 0 := by
    rw [h.weight]
    have := h.count
    rw [h.total] at ht
    omega
  obtain ⟨x,a,d,u,hd,he,hg⟩ := configuration A g hc (by decide) (by omega) hw
  exact obstruct h hn hz hg (hb.affine a d hd he)

end J2.Eight360
