module

public import J2.Twenty345.Shapes
public import J2.Twenty345.Seven.Linear

/-! # The third moment is a nonzero monomial -/

@[expose] public section
noncomputable section
namespace J2.Twenty345
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

open Minors Poles Residue MomentOrder

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f A : K[X]} {T : ℕ → Plane K}
    {s : Finset K} {m : K → ℕ} {u c : K}

theorem Column.linear (h : Column f s m u c A) (hs : Remaining s m) : A.natDegree = 1 := by
  obtain ⟨V,hV⟩ := Good.over_prime K (by decide : Nat.Prime 7)
  obtain ⟨x,v,B,hx,hl,he⟩ := h.patch V
  have hd := h.degree
  rw [hs.triples] at hd
  by_contra hn
  exact Seven.nonconstant hx hs hl (by omega)

namespace Input

variable (h : Input P Q R f J)
include h

theorem no_fourth_zero : ¬PowerMoments f 3 7 4 := by
  intro he
  obtain ⟨s,m,u,c,A,hc⟩ := h.column
  have hh := h.remaining hc
  have hn := h.profile.1
  obtain ⟨a,b,v,p,hb⟩ := affine_powers he (by omega) hc.roots (by omega) hc.factor
  have h₀ := hb hh.triples
  subst b
  have hd : Column f s m u v (C a) := by
    refine { hc with constant := p.ne, degree := ?_, powers := ?_ }
    · rw [natDegree_C,hh.triples];decide
    intro i hi hm
    simpa using p.eqn i hi hm
  have := hd.linear hh
  rw [natDegree_C] at this
  contradiction

theorem third_ne (ht : Moments P Q T) : (forward T 40 3).coeff 6 ≠ 0 := by
  intro he
  apply h.no_fourth_zero
  apply h.toFace.five_three_of_tests (by decide) h.upper
  intro j hj
  rcases (show j < 3 ∨ j = 3 by omega) with hj|rfl
  · exact tests h.toData h.upper (by decide) (.inl le_rfl) (by omega)
  rw [forward,slice_coeff] at he
  exact Test.plain ⟨P,T 3,(ht 3).forward _,he⟩

theorem low (ht : Moments P Q T) (j i : ℕ) (hi : i < 6) :
    (forward T 40 j).coeff i = 0 := by
  rw [forward,slice_coeff]
  exact early h.toData h.upper (by omega) (.inl hi)
    (G := y K^j) ⟨P,T j,(ht j).forward _,rfl⟩

theorem third_degree (ht : Moments P Q T) (j : ℕ) (hj : j ≤ 3) (i : ℕ)
    (he : (forward T 40 j).coeff i ≠ 0) : j = 3 ∧ i = 6 := by
  induction j using Nat.strong_induction_on generalizing i with
  | h j ih =>
    have hi : ¬i < 6 := fun e => he (h.low ht j i e)
    have hp : Prefix P Q 40 60 6 j := by
      intro d hd
      refine ⟨_,ht d,fun r => ?_⟩
      rw [← slice_coeff,← forward]
      by_contra hn
      have := ih d hd (by omega) r hn
      omega
    rw [forward,slice_coeff] at he
    have := ceiling h.table (by decide) h.source (by decide) (E' := 230) rfl (F' := 345)
      rfl (by decide) hp (ht j) he
    omega

theorem lower_zero (ht : Moments P Q T) {j : ℕ} (hj : j < 3) : forward T 40 j = 0 := by
  ext i
  rw [coeff_zero]
  by_contra hn
  have := h.third_degree ht j hj.le i hn
  omega

theorem third (ht : Moments P Q T) :
    ∃ a : K, a ≠ 0 ∧ forward T 40 3 = C a*X^6 := by
  refine ⟨_,h.third_ne ht,?_⟩
  ext i
  rw [coeff_C_mul_X_pow]
  split
  · subst i; rfl
  by_contra hn
  have := h.third_degree ht 3 le_rfl i hn
  omega

end Input

end J2.Twenty345
