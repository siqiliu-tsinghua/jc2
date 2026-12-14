module

public import J2.SevenOrbit.Small

/-! # Completing the polynomial cusp through horizontal order 31 -/

@[expose] public section
noncomputable section
namespace J2.SevenOrbit
open Polynomial Residue

variable {K : Type*} [Field K] {P Q R S : Plane K} {f g : Polynomial K}
  {J z α β : K} {A : ℤ} {k : ℕ}

def residual (P Q : Plane K) (a b c : K) :=
  Q^2-P^3-MvPolynomial.C a*(x K^8*(P*Q))-
    MvPolynomial.C b*(x K^16*P^2)-MvPolynomial.C c*(x K^24*Q)

variable [CharZero K]

theorem Ready.correct (h : Ready P Q f J) :
    ∃ a b c : K, x K^32 ∣ SevenOrbit.residual P Q a b c := by
  have hp : Layer 0 1 48 (P^3) 48 (f^6) := by
    rw [show (6:ℕ) = 2*3 from rfl,pow_mul]
    exact h.base.pow 3
  have hq : Layer 0 1 48 (Q^2) 48 (f^6) := by
    rw [show (6:ℕ) = 3*2 from rfl,pow_mul]
    exact h.right.pow 2
  have hl := h.gap h.residual (A := 48) (by decide) (by decide) (hq.drop hp (by decide))
  have ht : Layer 0 1 48 (x K^8*(P*Q)) 40 (f^5) := by
    rw [show (5:ℕ) = 2+3 from rfl,pow_add]
    exact (h.base.mul h.right).pad (by decide)
  obtain ⟨a,ha,ha'⟩ := h.step h.residual (by decide) (by decide) hl ht (by decide) h.eighth
  have hm : Layer 0 1 48 (x K^16*P^2) 32 (f^4) := by
    rw [show (4:ℕ) = 2*2 from rfl,pow_mul]
    exact (h.base.pow 2).pad (by decide)
  obtain ⟨b,hb,hb'⟩ := h.step ha (by decide) (by decide) ha' hm (by decide) (middle P)
  have he : Layer 0 1 48 (x K^24*Q) 24 (f^3) := h.right.pad (by decide)
  obtain ⟨c,_,hc⟩ := h.step hb (by decide) (by decide) hb' he (by decide) h.last
  refine ⟨a,b,c,x_pow_dvd ?_⟩
  intro d hd
  have := hc d hd
  rw [wt_inward] at this
  omega

def leftShift (a : K) (P : Plane K) := P + MvPolynomial.C a*x K^16

def rightShift (b c : K) (P Q : Plane K) :=
  Q - MvPolynomial.C b*(x K^8*P) - MvPolynomial.C c*x K^24

theorem complete {a b c : K} (h : x K^32 ∣ residual P Q a b c) :
    ∃ l t u : K, x K^32 ∣ rightShift t u P Q ^ 2 - leftShift l P ^ 3 := by
  let t := a/2
  let u := c/2
  let l := (b+t^2)/3
  have h₁ : a = 2*t := by unfold t; ring
  have h₂ : b = 3*l-t^2 := by unfold l; ring
  have h₃ : c = 2*u := by unfold u; ring
  rw [h₁,h₂,h₃] at h
  obtain ⟨S,hS⟩ := h
  refine ⟨l,t,u,S+MvPolynomial.C (2*t*u-3*l^2)*P+MvPolynomial.C (u^2-l^3)*x K^16,?_⟩
  rw [mul_add,mul_add,← hS]
  simp only [residual,rightShift,leftShift,map_mul,map_sub,map_pow,map_ofNat]
  ring

theorem High.cusp [IsAlgClosed K] (h : High P Q f z J) :
    ∃ l t u : K, x K^32 ∣ rightShift t u P Q ^ 2 - leftShift l P ^ 3 := by
  obtain ⟨a,b,c,hr⟩ := h.ready.correct
  have hu : (center (-z)).comp (center z) = AlgHom.id K (Plane K) := by
    ext i
    fin_cases i <;> simp [center]
  have hh := map_dvd (center (-z)) hr
  have hc (T : Plane K) : center (-z) (center z T) = T :=
    DFunLike.congr_fun hu T
  have hv : center (-z) (x K) = x K := subst_x _ _
  have hs (c : K) : center (-z) (MvPolynomial.C c) = MvPolynomial.C c := subst_C _ _ _
  simp only [residual,map_mul,map_pow,map_sub,hc,hv,hs] at hh
  exact complete (a := a) (b := b) (c := c) hh

end J2.SevenOrbit
