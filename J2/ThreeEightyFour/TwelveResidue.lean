module

public import J2.ThreeEightyFour.TwelveTransport
public import J2.Good.Family

/-! # Keeping both polynomials nonzero in the residue field -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Twelve
open Polynomial Residue Poles Cluster CommonRow Good IsLocalRing

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G : Plane K} {z w a b J v : K} {f L : K[X]} {i j n : ℕ}

variable {A B D M R T : K[X]} {c d r : K}


variable {O : ValuationSubring K} {A₀ L₀ : (ResidueField O)[X]}

omit [CharZero K] in
theorem Relations.transfer (g : Relations A L B R v) (hm : A.Monic) (hl : L.Monic)
    (ha : RedPoly O A A₀) (ht : RedPoly O L L₀) (hd : L₀.natDegree = 3) :
    ∃ B₀ R₀ : (ResidueField O)[X], ∃ v₀ : ResidueField O, Relations A₀ L₀ B₀ R₀ v₀ := by
  obtain ⟨a,U,hna,hu,i,hi⟩ := weighted_family O (fun i : Bool => if i then C v else B)
    (fun i => if i then 2 else 1) (by decide) ⟨false,g.bn⟩
  obtain ⟨b,V,hnb,hv,j,hj⟩ := weighted_family O (fun _ : Unit => R)
    (fun _ => 1) (by decide) ⟨(),g.rn⟩
  have hB : RedPoly O (C a*B) (U false) := by simpa using hu false
  have hc : RedPoly O (C (a^2*v)) (U true) := by simpa using hu true
  have hR : RedPoly O (C b*R) (V j) := by simpa using hv j
  obtain ⟨h₀,h₁⟩ := hc.of_const
  have gs := g.mul hna hnb
  have hs := ht.dvd ((((hB.pow 2).mul (ha.pow 5)).mul ht.deriv).sub h₀.const)
    hl gs.square
  refine ⟨U false,V j,_,hB.degree gs.bd,hR.degree gs.rd,?_,hj,hs,?_⟩
  · cases i
    · exact hi
    · exact nonzero_of_square hd (fun he => hi (h₁.trans (by rw [he,map_zero]))) hs
  · have hk := ha.deriv.mul ht
    exact ha.dvd (((hk.mul ((hB.deriv.mul hR).sub (hB.mul hR.deriv)))).sub
      ((hk.deriv.mul hB).mul hR)) hm gs.minor

end J2.ThreeEightyFour.Twelve
