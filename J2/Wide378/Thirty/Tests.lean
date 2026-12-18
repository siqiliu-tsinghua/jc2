module

public import J2.Wide378.Thirty.Transport
public import J2.Mother26.Probes

/-! # Three tests with an even leading form -/

@[expose] public section
noncomputable section
namespace J2.Wide378.Thirty
open Poles Residue
open scoped Classical

namespace Tests
open MvPolynomial Cluster
open Mother26.Test (D U L M U₁ L₁ W L₂ gamma eta identity
  step step_x first second quotients Quotient)

variable {K : Type*} [Field K] {B E b d : K} {n p : ℕ}

def weight (B E : K) (n p : ℕ) := x K^n * U B E^2 * L B E^p * M B E

private theorem rim (hb : B = 2*b+d) (he : E = b*(b+d)) (hn : n+2+p*3+5 = 13) :
    Rim 13 (tilt b (weight B E n p)) d := by
  obtain ⟨hu,hl,hm⟩ := Mother26.Test.widths hb he
  rw [weight,map_mul,map_mul,map_mul,map_pow,show tilt b (x K) = x K from subst_x _ _,
    map_pow,map_pow,← hn]
  exact (((Rim.x_power _ _).mul (hu.power 2)).mul (hl.power _)).mul hm

private theorem at_zero (B E : K) :
    x K^3 ∣ zoom 3 1 (L B E) ∧ x K^6 ∣ zoom 3 1 (M B E) := by
  let H := (x K^3*y K-2-C B*x K)*y K
  have hd : zoom 3 1 (D B E) = 1+C B*x K+C E*x K^2+x K^3*H := by
    simp only [D,zoom,H,map_add,map_sub,map_pow,map_mul,map_one,subst_x,subst_y,subst_C]
    ring
  have hu : zoom 3 1 (U B E)-1 = x K*((C B-1)+C E*x K+x K^2*H) := by
    rw [U,map_sub,hd,show zoom 3 1 (x K) = x K^1 from subst_x _ _]
    ring
  have hl : x K^3 ∣ zoom 3 1 (L B E) := by
    refine ⟨zoom 3 1 (U B E)^2*(y K+H)+C E*zoom 3 1 (U B E)*
      ((C B-1)+C E*x K+x K^2*H),?_⟩
    rw [L,map_sub,map_mul,map_pow,map_sub,map_add,map_sub,map_one,hd,map_mul,map_mul,
      map_mul,map_pow,show zoom 3 1 (x K) = x K^1 from subst_x _ _,
      show zoom 3 1 (y K) = x K^3*y K from subst_y _ _,
      show zoom 3 1 (C B) = C B from subst_C _ _ _,
      show zoom 3 1 (C E) = C E from subst_C _ _ _]
    linear_combination C E*x K^2*zoom 3 1 (U B E)*hu
  refine ⟨hl,x_pow_cancel (P := zoom 3 1 (D B E)) (by simp [hd]) ?_⟩
  obtain ⟨T,ht⟩ := hl
  refine ⟨T^2+C (gamma B E)*T+C (eta B E),?_⟩
  rw [← map_mul,identity,map_add,map_add,map_pow,map_mul,map_mul,map_mul,map_pow,map_pow,
    ht,show zoom 3 1 (x K) = x K^1 from subst_x _ _,
    show zoom 3 1 (C (gamma B E)) = C (gamma B E) from subst_C _ _ _,
    show zoom 3 1 (C (eta B E)) = C (eta B E) from subst_C _ _ _]
  ring

private theorem origin (B E : K) (hn : n+3*p+6 = 12) :
    x K^12 ∣ zoom 3 1 (weight B E n p) := by
  obtain ⟨⟨T,ht⟩,⟨V,hv⟩⟩ := at_zero B E
  refine ⟨zoom 3 1 (U B E)^2*T^p*V,?_⟩
  rw [weight,map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,ht,hv,
    show zoom 3 1 (x K) = x K^1 from subst_x _ _,pow_one,← hn,pow_add,pow_add,pow_mul,mul_pow]
  ring

def test (B E : K) (T : Plane K) (p : ℕ) := W B E^2*L₂ B E^p*T

structure Probes (B E : K) (T A V : Plane K) : Prop where
  quotient : Quotient B E T
  read : ∀ p : ℕ, p ≤ 2 → AtIndex A (test B E T p*V) 22 160 0 0

variable {P Q : Plane K} {J j α β : K} {f g : Polynomial K}

theorem probes [CharZero K] [IsAlgClosed K] (h : Frame P Q f 1 J) (s : Aligned P Q g α β j) :
    ∃ B E T, Probes B E T (focus 1 2 22 (center 1 (childAt 60 α P)))
      (focus 1 2 33 (center 1 (childAt 90 β Q))) := by
  obtain ⟨b,d,w⟩ := h.window
  let B := 2*b+d
  let E := b*(b+d)
  obtain ⟨S,T,hs,ht,he⟩ := quotients B E
  refine ⟨B,E,T,he,?_⟩
  intro p hp
  let n := 6-3*p
  let k := 2-p
  let G := x K^k*U₁ B E^2*L₁ B E^p*S
  refine s.transport h w (rim (B := B) (E := E) (n := n) (p := p)
    rfl rfl (by unfold n; omega)) (origin _ _ (by unfold n; omega)) (G := G) ?_ ?_
  · obtain ⟨_,hu,hl⟩ := first B E
    change step (weight B E n p) = _
    have hn : 2*n+4+5*p+8 = 22+k := by unfold n k; omega
    rw [weight,map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,step_x,hu,hl,hs,
      mul_pow,mul_pow,← pow_mul,← pow_mul]
    unfold G
    calc
      _ = x K^(2*n+4+5*p+8)*(U₁ B E^2*L₁ B E^p*S) := by ring
      _ = _ := by rw [hn,pow_add]; ring
  obtain ⟨_,hu,hl⟩ := second B E
  change step G = _
  have hk : 2*k+2+2*p+4 = 10 := by unfold k; omega
  unfold G test
  rw [map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,step_x,hu,hl,ht,
    mul_pow,mul_pow,← pow_mul,← pow_mul,← hk]
  ring

end Tests

end J2.Wide378.Thirty
