module

public import J2.Orbit363.Fit

/-! # Auxiliary weights at indices 14, 16, 17 and 18 -/

@[expose] public section
noncomputable section
namespace J2.Orbit363
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v : K} {i j k l m n d N p q D c r s M : ℕ} {w : Weight} {L : ℤ}
variable {A B T : K[X]} {α β γ δ c₀ z₁ : K} {S W : Plane K}


variable {u Λ μ ν ω θ σ ξ : K} {L₀ D₀ Z Y : K[X]}
variable {h h' : ℤ}

def line (b α β a : K) := cubic b α β-MvPolynomial.C a*x K
def first (b α β a z : K) := y K*line b α β a - MvPolynomial.C (z^4)
def second (b α β a z : K) : Plane K :=
  MvPolynomial.C (z^8) * (y K^2+MvPolynomial.C b*(x K^3*y K)+MvPolynomial.C α*x K^2) +
  (y K*line b α β a*line b α β a*cubic b α β -
    MvPolynomial.C (2*z^4)*(line b α β a*cubic b α β))

def aux (b α β a z : K) : Plane K :=
  (cubic b α β-MvPolynomial.C α*(x K^2*y K))*line b α β a*line b α β a -
    MvPolynomial.C (2*z^4)*((y K^2+MvPolynomial.C b*(x K^3*y K))*line b α β a) +
    MvPolynomial.C (z^8)*(y K+MvPolynomial.C b*x K^3)

def third (b α β a z : K) :=
  second b α β a z*line b α β a-MvPolynomial.C (z^4)*aux b α β a z

def fourth (b α β a z : K) :=
  second b α β a z*line b α β a*line b α β a-MvPolynomial.C (z^8)*first b α β a z^2

theorem first_fit : Fit b α β (first b α β a z) 1 0 := by
  have hl : Fit b α β (y K*line b α β a) 1 0 := (Fit.point b α β).binom a
  have hc := ((Fit.unit b α β).scale (z^4)).weaken (by decide : 0 ≤ 1) (h' := 0) (by decide)
  simpa only [first,mul_one] using hl.sub hc

theorem term_fit : Fit b α β (y K^2+MvPolynomial.C b*(x K^3*y K)) 3 2 :=
  ((Fit.monomial b α β 2 (by decide)).weaken (by decide) (by decide)).add
    (((Fit.point b α β).pad 3).scale b)

theorem line_fit : Fit b α β (line b α β a) 1 1 := by
  simpa [line] using (Fit.unit b α β).binom a

theorem square_fit : Fit b α β (first b α β a z^2) 3 0 := by
  have hl : Fit b α β (y K^2*line b α β a*line b α β a) 3 0 :=
    ((Fit.monomial b α β 2 (by decide)).binom a).binom a
  have hc := ((Fit.point b α β).binom a).scale (2*z^4)
  have hh := (hl.sub (hc.weaken (by decide) (by decide))).add
    (((Fit.unit b α β).scale (z^8)).weaken (by decide) (by decide))
  convert hh using 1
  simp only [first,line,map_pow,map_mul,map_ofNat]
  ring

theorem second_fit : Fit b α β (second b α β a z) 3 2 := by
  have h₂ : Fit b α β (MvPolynomial.C α*x K^2) 3 2 := by
    simpa using (((Fit.unit b α β).pad 2).scale α).weaken (m := 3) (h' := 2)
      (by decide) (by decide)
  exact ((term_fit.add h₂).scale _).add
    ((((Fit.point b α β).binom a).binom a).times.sub
      ((line_fit.times.scale _).weaken (by decide) (by decide)))

theorem aux_fit : Fit b α β (aux b α β a z) 4 3 := by
  have h₁ : Fit b α β (cubic b α β) 2 1 := by
    simpa using (Fit.unit b α β).times.weaken (m := 2) (h' := 1) (by decide) (by decide)
  have h₂ := ((Fit.point b α β).pad 2).scale α
  have h₃ : Fit b α β (y K+MvPolynomial.C b*x K^3) 4 3 := by
    refine ((Fit.point b α β).weaken (by decide) (by decide)).add ?_
    simpa using (((Fit.unit b α β).pad 3).scale b).weaken (m := 4) (h' := 3)
      (by decide) (by decide)
  exact ((((h₁.sub h₂).binom a).binom a).sub ((term_fit.binom a).scale _)).add (h₃.scale _)

theorem third_fit : Fit b α β (third b α β a z) 4 3 :=
  (second_fit.binom a).sub (aux_fit.scale _)

theorem fourth_fit : Fit b α β (fourth b α β a z) 5 0 :=
  (((second_fit.binom a).binom a).weaken (by decide) (by decide)).sub
    ((square_fit.scale _).weaken (by decide) (by decide))

end J2.Orbit363
