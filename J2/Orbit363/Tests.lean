module

public import J2.Orbit363.Base
public import J2.Residue.Linear

/-! # Weighted tests for the moving cubic -/

@[expose] public section
noncomputable section
namespace J2.Orbit363
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v : K} {i j k l m n d N p q D c r s M : ℕ} {w : Weight} {L : ℤ}
variable {A B T : K[X]} {α β γ δ c₀ z₁ : K} {S W : Plane K}
variable {β₁ : K}

def cubic (b c d : K) : Plane K :=
  y K^3+MvPolynomial.C b*(x K^3*y K^2)+MvPolynomial.C c*(x K^2*y K)+MvPolynomial.C d*x K^5

@[simp] theorem cubic_border (b c d : K) : border (cubic b c d) = X^3 := by simp [cubic]

def Quiet (P Q G : Plane K) (i : ℕ) :=
  ∃ S, Piece P (G*Q) P S 66 1024 ∧ entry S i 65 = 0

namespace Quiet

theorem add (h : Quiet P Q G i) (g : Quiet P Q H i) : Quiet P Q (G+H) i := by
  obtain ⟨S,hs,he⟩ := h
  obtain ⟨T,ht,hf⟩ := g
  exact ⟨_,by rw [add_mul]; exact hs.plus ht rfl,by rw [entry_add,he,hf,zero_add]⟩

theorem pad (h : Quiet P Q G i) (a : K) (j : ℕ) :
    Quiet P Q (MvPolynomial.C a*(x K^j*G)) (i+j) := by
  obtain ⟨S,hs,he⟩ := h
  obtain ⟨V,H,Z,U,hc,hp,hq⟩ := hs.data
  refine ⟨MvPolynomial.C a*(x K^j*S),⟨hs.monic,?_,V,MvPolynomial.C a*(x K^j*H),
    Z,MvPolynomial.C a*(x K^j*U),hc,hp,?_⟩,?_⟩
  · exact ((((bound_x K (axis 1)).pow j).mul hs.low).C_mul _).mono (by simp [axis])
  · linear_combination MvPolynomial.C a*x K^j*hq
  rw [entry_scale,entry_pad,he,mul_zero]

theorem scale (h : Quiet P Q G i) (a : K) : Quiet P Q (MvPolynomial.C a*G) i := by
  simpa using h.pad a 0

theorem sub (h : Quiet P Q G i) (g : Quiet P Q H i) : Quiet P Q (G-H) i := by
  simpa [sub_eq_add_neg] using h.add (g.scale (-1))

theorem atIndex (h : Quiet P Q G i) : AtIndex P (G*Q) 66 1024 i 0 := by
  obtain ⟨S,hs⟩ := h
  exact ⟨P,S,hs⟩

end Quiet

def Tests (P Q : Plane K) (b c d : K) :=
  ∀ {i j k : ℕ}, k ≤ 2 → j+11+k/2 < i → Quiet P Q (y K^k*cubic b c d^j) i

theorem Tests.double (h : Tests P Q b α β) (hj : j < 11) :
    Test P Q 66 1024 16 j := by
  have hh := h (k := j%3) (j := j/3) (i := 16) (by omega) (by omega)
  obtain ⟨S,hs,he⟩ := hh
  refine ⟨_,0,?_,fun _ => rfl,_,S,hs,he⟩
  rw [map_mul,map_pow,border_y,map_pow,cubic_border,← pow_mul,← pow_add,Nat.mod_add_div]
  simp

end J2.Orbit363
