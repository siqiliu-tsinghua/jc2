module

public import J2.Orbit360.QuintMoment

/-! # A quadratic through the first jets of two quintuple centres -/

@[expose] public section
noncomputable section
namespace J2.Orbit360
open Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v : K} {i j k l m n d N p q D c r s M : ℕ} {w : Weight} {L : ℤ}
variable {α β γ δ c₀ z₁ : K} {S W : Plane K}



namespace Quint
open MvPolynomial

def conic (z b α γ t : K) :=
  (y K-C z-C α*x K)*(y K-C b-C γ*x K)+C t*x K^2

theorem swap : conic z b α γ t = conic b z γ α t := by rw [conic,conic,mul_comm]

theorem small : Bound (dir 1 1) (conic z b α γ t) 2 := by
  have he (a d : K) : Bound (dir 1 1) (y K-C a-C d*x K) 1 :=
    ((bound_y K _).sub ((bound_C _ _).mono (by decide))).sub ((bound_x K _).C_mul _)
  exact ((he z α).mul (he b γ)).add (((bound_x K (dir 1 1)).pow 2).C_mul _)

theorem base (hz : z ≠ 0) (hb : b ≠ 0) :
    (border (conic z b α γ t ^ 2)).eval 0 ≠ 0 := by
  simp [conic,hz,hb]

theorem jet (S : Plane K) :
    ∃ W, test 7 3 z α (C β+x K^3*S) (conic z b α γ t) = x K^6*W ∧
      border W = Polynomial.C (β*(z-b)+t) := by
  let L := C β+x K*y K+x K^3*S
  let V := C z+ x K^7*y K+C α*x K^3+x K^6*(C β+x K^3*S)
  refine ⟨L*(V-C b-C γ*x K^3)+C t,?_,?_⟩
  · simp only [conic,test,map_add,map_sub,map_mul,map_pow,subst_C,subst_x,subst_y]
    unfold L V
    ring
  simp [L,V]

theorem early (he : β*(z-b)+t = 0) (S : Plane K) :
    x K^14 ∣ test 7 3 z α (C β+x K^3*S) (conic z b α γ t ^ 2) := by
  obtain ⟨W,hW,h₀⟩ := jet (z := z) (b := b) (α := α) (β := β) (γ := γ) (t := t) S
  rw [he,map_zero] at h₀
  obtain ⟨L,hL⟩ := x_dvd h₀
  refine ⟨L^2,?_⟩
  rw [map_pow,hW,hL]
  ring

end Quint

end J2.Orbit360
