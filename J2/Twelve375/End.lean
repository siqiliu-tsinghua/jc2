module

public import J2.Twelve375.Projection

/-! # The twelvefold point in degree 375 -/

@[expose] public section
noncomputable section
namespace J2.Twelve375
open MvPolynomial Poles Residue
open scoped Classical

open Check

variable {K : Type*} [Field K] {σ : ℕ → K} {P Q H : Plane K} {z : K}

section
variable [CharP K 17]

theorem on_chart (h : Zeroes σ projective) (hw : value σ 349 = 1) : False := by
  have hs := h.atOne hw 20
  -- The first obstruction reduces to d²(10p + 6). The angular equation
  -- supplies the inverse of its second factor.
  have hd : value σ 103 = 0 := hs.modPower (p := 17) (k := 2)
    (g := [[[(4,523,12),(4,1,16),(0,10609,5)]]]) (by decide +kernel)
  have hz := (hs.erase hd).modProof (p := 17) (f := (0,1,[(1,1)])) (c := bezout)
    (by decide +kernel)
  change Check.eval σ [(1,1)] = 0 at hz
  simp [Check.eval,value_one] at hz

theorem no_reduction (h : Zeroes σ projective) (hn : ∃ x ∈ support, value σ x ≠ 0) : False := by
  by_cases hw : value σ 349 = 0
  · have hs := h.erase hw
    have hp : value σ 523 = 0 := hs.modPower (p := 17) (k := 2)
      (g := [[[(0,1,5)]]]) (by decide +kernel)
    have hq : value σ 107 = 0 := hs.modPower (p := 17) (k := 3)
      (g := [[[(1,1,5)]]]) (by decide +kernel)
    have hr : value σ 109 = 0 := hs.modPower (p := 17) (k := 5)
      (g := [[[(2,1,12)]]]) (by decide +kernel)
    have hd : value σ 103 = 0 := hs.modPower (p := 17) (k := 4)
      (g := [[[(3,1,13)]]]) (by decide +kernel)
    have hh : value σ 2 = 0 := hs.modPower (p := 17) (k := 2)
      (g := [[[(5,1,5)]]]) (by decide +kernel)
    simp [support,hw,hp,hq,hr,hd,hh] at hn
  obtain ⟨τ,ht,hu⟩ := h.normalize degree_test (by exact List.mem_cons_self) rfl hw
  exact on_chart ht hu

end

theorem exclude [CharZero K] [IsAlgClosed K]
    (g : Branch P Q H z 75 3 5 60 15 5 1 15 4 12) : False := by
  obtain ⟨_,_,_,_,_,hi⟩ := input g
  obtain ⟨_,_,_,_,_,ht⟩ := normalize hi
  obtain ⟨σ,h⟩ := ht.start
  have hw : value (lifted σ) 349 ≠ 0 := by
    rw [lifted_value _ (by decide),show (349:ℕ) = tag 3 2 3 by decide +kernel,h.one]
    exact one_ne_zero
  obtain ⟨A,hc,ρ,hr,hn⟩ := h.lift.project (by decide : Nat.Prime 17) degree_test
    ⟨349,List.mem_cons_self,hw⟩
  exact no_reduction hr hn

end J2.Twelve375
