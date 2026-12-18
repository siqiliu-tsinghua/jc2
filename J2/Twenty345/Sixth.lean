module

public import J2.Twenty345.Seven.Separate

/-! # The sixth determinant cannot vanish -/

@[expose] public section
noncomputable section
namespace J2.Twenty345
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

open Poles Minors
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f A : K[X]} {T : ℕ → Plane K}
    {s : Finset K} {m : K → ℕ} {u c : K}
variable {U : K[X]} {v : K}

theorem Link.degreeU (h : Link f s m u c A U v) : U.natDegree = 1 := by
  obtain ⟨V,hV⟩ := Good.over_prime K (by decide : Nat.Prime 7)
  obtain ⟨x,w,B,E,hx,l,p,hb,he⟩ := Seven.normalized h V
  have hd := he.le.trans h.linearU
  obtain ⟨_,z,hz⟩ := Seven.separate hx (Seven.cluster h.shape) l hb.le p hd
  exact he.symm.trans (hz.degree hd)

theorem Input.sixth (h : Input P Q R f J) (ht : Moments P Q T) :
    ∃ b : K, b ≠ 0 ∧ principalDet (forward T 40) 6 = C b*X^39 := by
  obtain ⟨s,m,u,A,U,v,l,he⟩ := h.link ht
  have hn : principalDet (forward T 40) 6 ≠ 0 := by
    intro hz
    have hh := l.degreeU
    rw [he.mp hz,natDegree_one] at hh
    contradiction
  obtain ⟨α,a,g⟩ := h.spots
  obtain ⟨_,_,hh⟩ := h.lead g ht 1
  have heq : principalDet (forward T 40) 6 =
      C ((principalDet (forward T 40) 6).coeff 39)*X^39 := by
    ext i
    rw [coeff_C_mul_X_pow]
    split
    · subst i; rfl
    rcases lt_or_ge i 39 with hi|hi
    · exact (hh.smaller hi).coeff
    exact coeff_eq_zero_of_natDegree_lt ((bound h.toData ht 5).trans_lt (show 39 < i by omega))
  exact ⟨_,fun e => hn (by rw [heq,e,map_zero,zero_mul]),heq⟩

end J2.Twenty345
