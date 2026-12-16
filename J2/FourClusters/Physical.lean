module

public import J2.FourClusters.Contact

/-! # The physical polynomial identity and translations of its second coordinate -/

@[expose] public section
noncomputable section
namespace J2.FourClusters
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K]
    {P Q H R U V T W G A B D E : Plane K} {J u v w p q z a b l c : K}
    {f g L M : K[X]} {m n i j k N : ℕ}

variable {d e r s t : K}


open GD (Agree)
open MvPolynomial (pderiv)

variable {ζ μ η : Fin 4 → K[X]} {ξ : Fin 4 → K}

abbrev phys (e : ℕ) (P : Plane K) := IntegralAxis.chart 3 e P

theorem phys_add (e : ℕ) (P Q : Plane K) :
    phys e (P+Q) = phys e P+phys e Q := by simp [phys,IntegralAxis.chart]

theorem phys_mul (hp : Band P m) (hq : Band Q n) :
    phys (m+n) (P*Q) = phys m P*phys n Q := by
  apply inflateX_injective (by decide : 0 < 3)
  have h := hp.mul hq
  rw [← Nat.cast_add] at h
  rw [map_mul,phys,phys,phys,IntegralAxis.stretch h.grid (by decide),
    IntegralAxis.stretch hp.grid (by decide),IntegralAxis.stretch hq.grid (by decide),
    Nat.cast_add,hp.bound.reindex_mul hq.bound]

theorem phys_term (n i j : ℕ) (c : K) :
    phys n (MvPolynomial.C c*(x K^i*y K^j)) =
      MvPolynomial.C c*(x K^((n-(i+j))/3)*y K^j) := by
  have he := monomial_pair (idx i j) c
  rw [idx_left,idx_right] at he
  rw [phys,IntegralAxis.chart,← he,reindex_monomial,deflateX_monomial,monomial_pair]
  simp only [idx_left,idx_right,wt_dir,mul_one,← Nat.cast_add,Int.toNat_sub]

theorem phys_pad (m : ℕ) (h : Band P n) : phys (m+n) (x K^m*P) = phys n P := by
  have hm : Band (x K^m) m := by simpa using (Band.left K).pow m
  have hp : phys m (x K^m) = 1 := by simpa using phys_term m m 0 (1:K)
  rw [phys_mul hm h,hp,one_mul]

/-- The first two coefficients modulo the quartic suffice for the
Jacobian on it and at a possible intersection of its components. -/
def Identity (U V W : Plane K) (J : K) : Prop :=
  ∃ A B : Plane K, ∃ c : K, jac (U*(U*A+V)+MvPolynomial.C c) (U*B+W) =
    MvPolynomial.C J*x K^2

theorem physical (hj : jac (phys 48 P) (phys 64 Q) = MvPolynomial.C J*x K^2)
    (hu : Band U 4) (hh : Band H 44) (ht : Band T 40) (hr : Band R 60)
    (hv : Band V 3) (hw : Band W 3)
    (hp : P = U*H+x K^48*MvPolynomial.C c) (he : H = U*T+x K^41*V)
    (hq : Q = U*R+x K^61*W) : Identity (phys 4 U) (phys 3 V) (phys 3 W) J := by
  have h₁ : phys 48 (U*H) = _ := phys_mul (m := 4) (n := 44) hu hh
  have h₂ : phys 44 (U*T) = _ := phys_mul (m := 4) (n := 40) hu ht
  have h₃ : phys 64 (U*R) = _ := phys_mul (m := 4) (n := 60) hu hr
  have h₄ : phys 48 (x K^48*MvPolynomial.C c) = MvPolynomial.C c := by
    simpa [mul_comm] using phys_term 48 48 0 c
  have h₅ : phys 44 (x K^41*V) = phys 3 V := phys_pad (n := 3) 41 hv
  have h₆ : phys 64 (x K^61*W) = phys 3 W := phys_pad (n := 3) 61 hw
  rw [hp,hq,phys_add,phys_add,h₁,h₃,he,phys_add,h₂,h₄,h₅,h₆] at hj
  exact ⟨_,_,_,hj⟩

def shear (c : K) := translateY (C c*X)

theorem shear_eq (c : K) : shear c = subst (x K) (shiftY 1 c) := by
  simp [shear,translateY,shiftY]

@[simp] theorem shear_x (c : K) : shear c (x K) = x K := by simp [shear_eq]
@[simp] theorem shear_C (c z : K) : shear c (MvPolynomial.C z) = MvPolynomial.C z := by
  simp [shear_eq]

theorem Band.shear {n : ℤ} (h : Band P n) (c : K) : Band (FourClusters.shear c P) n := by
  rw [shear_eq]
  exact ⟨h.bound.subst (bound_x _ _) (bound_shiftY (by decide) _),h.grid.shift (by decide) _⟩

theorem shear_border (c : K) (P : Plane K) : border (shear c P) = border P :=
  translateY_border (by simp) _

theorem shear_eval (c : K) (P : Plane K) (f : K[X]) :
    atCurve (f-C c*X) (shear c P) = atCurve f P := by rw [shear,← at_add,sub_add_cancel]

theorem Data.shear (h : Data P Q f J) (c : K) : Data (FourClusters.shear c P)
    (FourClusters.shear c Q) f J := by
  refine ⟨⟨?_,(h.firstBand.shear c).grid,(h.secondBand.shear c).grid⟩,h.roots,
    (h.firstBand.shear c).bound,(h.secondBand.shear c).bound⟩
  rw [shear_eq]
  exact h.toInput.shift (by decide) c

end J2.FourClusters
