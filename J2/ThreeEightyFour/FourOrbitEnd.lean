module

public import J2.ThreeEightyFour.FourEliminate

/-! # The eleventh row excludes the three quadruple centres -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour
open Polynomial Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {z d a b c : K}

namespace FourOrbit

theorem impossible (hp : Table P 3) (hq : Table Q 4) (hd : d ≠ 0) (ha : a ≠ 0)
    (hj : localJac 12 16 P Q = MvPolynomial.C d*baseForm a b c^3) : False := by
  obtain ⟨p,t,v,z,hC,hA,hB⟩ := parameters hp hq hd ha hj
  have step (n : ℕ) (hn : n%2 = 1) (hs : n ≤ 11) :
      coeffX P n = 0 ∧ coeffX Q n = 0 ∧ forcing a c n = 0 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have h : OddGap P n := fun i hi ho => (ih i hi ho (by omega)).1
      have g : OddGap Q n := fun i hi ho => (ih i hi ho (by omega)).2.1
      have hc : 9 < n → c = 0 := by
        intro ht
        have hv := (ih 9 ht (by decide) (by decide)).2.2
        simpa [forcing,div_eq_zero_iff,ha] using hv
      obtain ⟨k,m,w,u,hr⟩ := response hp hq hd ha hj h g hn hs hc
      have hm := moments hp hq hj h g hn hr
      rw [hA,hB] at hm
      exact extinguish hC hn hs (fun he => by
        simp [forcing,show n ≠ 9 by omega,show n ≠ 11 by omega]) (scalar hC hm) hr
  have hh := (step 11 (by decide) (by decide)).2.2
  simp [forcing,div_eq_zero_iff,ha] at hh

end FourOrbit

theorem track20 (g : Routed P Q H z 3 4 80 16 80 16 16 3 16 13 4 ⟨80,16,[]⟩) : False := by
  obtain ⟨E,G,d,a,b,c,hE,hG,hd,ha,hj⟩ := FourOrbit.pair g.toBranch
  exact FourOrbit.impossible hE hG hd ha hj

end J2.ThreeEightyFour
