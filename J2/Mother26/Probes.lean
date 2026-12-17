module

public import J2.Mother26.Weights

/-! # Two successive changes of scale in the five tests

The same polynomial quotient is used in all five moments. Its first two
rows are fixed by the transported identity, since the new divisor has
constant row one. -/

@[expose] public section
noncomputable section
namespace J2.Mother26.Test
open MvPolynomial Residue Cluster

variable {K : Type*} [Field K] (B E : K)

private def step : Plane K →ₐ[K] Plane K := (zoom 1 2).comp (center 1)

private theorem step_x : step (x K) = x K^2 := by simp [step,zoom,center]
private theorem step_y : step (y K) = 1+x K*y K := by simp [step,zoom,center,add_comm]
private theorem step_C (a : K) : step (C a) = C a := by simp [step,zoom,center]

private def D₁ := y K^2-C B*x K*y K+C E*x K^2
private def U₁ := D₁ B E-1
private def L₁ := U₁ B E^2*(y K+x K*(D₁ B E-C B))-C E*x K*U₁ B E

private theorem first :
    step (D B E) = x K^2*D₁ B E ∧ step (U B E) = x K^2*U₁ B E ∧
      step (L B E) = x K^5*L₁ B E := by
  have hd : step (D B E) = x K^2*D₁ B E := by
    simp only [D,D₁,map_add,map_sub,map_mul,map_pow,map_one,step_x,step_y,step_C]
    ring
  have hu : step (U B E) = x K^2*U₁ B E := by rw [U,map_sub,hd,step_x,U₁]; ring
  refine ⟨hd,hu,?_⟩
  simp only [L,L₁,map_add,map_sub,map_mul,map_pow,map_one,step_x,step_y,step_C,hd,hu]
  ring

private theorem first_quotient : ∃ T : Plane K, step (M B E) = x K^8*T ∧
    D₁ B E*T = L₁ B E^2+C (gamma B E)*x K*L₁ B E+C (eta B E)*x K^2 := by
  obtain ⟨hd,_,hl⟩ := first B E
  have h : D₁ B E*step (M B E) = x K^8*
      (L₁ B E^2+C (gamma B E)*x K*L₁ B E+C (eta B E)*x K^2) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (show x K ≠ 0 from X_ne_zero _))
    rw [← mul_assoc,← hd,← map_mul,identity]
    simp only [map_add,map_mul,map_pow,hl,step_C,step_x]
    ring
  obtain ⟨T,ht⟩ := x_pow_cancel (P := D₁ B E) (Q := step (M B E)) (i := 8)
    (by simp [D₁]) ⟨_,h⟩
  rw [ht,mul_left_comm] at h
  exact ⟨T,ht,mul_left_cancel₀ (pow_ne_zero 8 (show x K ≠ 0 from X_ne_zero _)) h⟩

def W := 2*y K+x K*(y K^2-C B)-x K^2*C B*y K+C E*x K^3
def D₂ := 1+x K*W B E
def L₂ := W B E^2*(1+x K*y K+x K^2*(D₂ B E-C B))-C E*x K*W B E

def Quotient (T : Plane K) :=
  D₂ B E*T = L₂ B E^2+C (gamma B E)*L₂ B E+C (eta B E)

private theorem second :
    step (D₁ B E) = D₂ B E ∧ step (U₁ B E) = x K*W B E ∧
      step (L₁ B E) = x K^2*L₂ B E := by
  have hd : step (D₁ B E) = D₂ B E := by
    simp only [D₁,D₂,W,map_add,map_sub,map_mul,map_pow,step_x,step_y,step_C]
    ring
  have hu : step (U₁ B E) = x K*W B E := by rw [U₁,map_sub,hd,map_one,D₂]; ring
  refine ⟨hd,hu,?_⟩
  simp only [L₁,L₂,map_add,map_sub,map_mul,map_pow,step_x,step_y,step_C,hd,hu]
  ring

private theorem quotients : ∃ S T : Plane K, step (M B E) = x K^8*S ∧
    step S = x K^4*T ∧ Quotient B E T := by
  obtain ⟨S,hs,he⟩ := first_quotient B E
  obtain ⟨hd,_,hl⟩ := second B E
  have h : D₂ B E*step S = x K^4*(L₂ B E^2+C (gamma B E)*L₂ B E+C (eta B E)) := by
    rw [← hd,← map_mul,he]
    simp only [map_add,map_mul,map_pow,hl,step_C,step_x]
    ring
  obtain ⟨T,ht⟩ := x_pow_cancel (P := D₂ B E) (Q := step S) (i := 4)
    (by simp [D₂]) ⟨_,h⟩
  rw [ht,mul_left_comm] at h
  exact ⟨S,T,hs,ht,mul_left_cancel₀ (pow_ne_zero 4 (show x K ≠ 0 from X_ne_zero _)) h⟩

def test (T : Plane K) (p q : ℕ) := W B E*L₂ B E^p*T^q

structure Probes (T A V : Plane K) : Prop where
  quotient : Quotient B E T
  read : ∀ p q : ℕ, p ≤ 1 → p+2*q ≤ 4 → AtIndex A (test B E T p q*V) 22 160 1 0

variable {B E} {P Q : Plane K} {J j α β : K} {f g : Polynomial K}

theorem probes [CharZero K] [IsAlgClosed K] (h : Frame P Q f 1 J) (s : Aligned P Q g α β j) :
    ∃ B E T, Probes B E T (focus 1 2 22 (center 1 (childAt 52 α P)))
      (focus 1 2 33 (center 1 (childAt 78 β Q))) := by
  obtain ⟨b,d,w⟩ := h.window
  let B := 2*b+d
  let E := b*(b+d)
  obtain ⟨S,T,hs,ht,he⟩ := quotients B E
  refine ⟨B,E,T,he,?_⟩
  intro p q hp hq
  let n := 10-3*p-5*q
  let k := 4-p-2*q
  let G := x K^k*U₁ B E*L₁ B E^p*S^q
  refine s.transport h w (rim (B := B) (E := E) (n := n) (p := p) (q := q)
    rfl rfl (by unfold n; omega)) (origin _ _ (by unfold n; omega)) (G := G) ?_ ?_
  · obtain ⟨_,hu,hl⟩ := first B E
    change step (weight B E n p q) = _
    have hn : 2*n+2+5*p+8*q = 18+k := by unfold n k; omega
    rw [weight,map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,step_x,hu,hl,hs,
      mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul]
    unfold G
    calc
      _ = x K^(2*n+2+5*p+8*q)*(U₁ B E*L₁ B E^p*S^q) := by ring
      _ = _ := by rw [hn,pow_add]; ring
  obtain ⟨_,hu,hl⟩ := second B E
  change step G = _
  have hk : 2*k+1+2*p+4*q = 9 := by unfold k; omega
  unfold G test
  rw [map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,step_x,hu,hl,ht,
    mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul,← hk]
  ring

end J2.Mother26.Test
