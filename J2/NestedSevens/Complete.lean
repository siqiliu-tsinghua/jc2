module

public import J2.NestedSevens.Input
public import J2.SixPair.Outputs

/-! # Completing the quadratic and cubic outputs at heights 28 and 42 -/

@[expose] public section
noncomputable section
namespace J2.NestedSevens
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] {P Q H T U V W : Plane K} {f g : K[X]} {J z w v : K}
  {F : ℕ → Plane K → Plane K → Plane K}

def form (P Q : Plane K) (a b c d e : K) :=
  Q^2-P^3-MvPolynomial.C a*(x K^14*(P*Q))-MvPolynomial.C b*(x K^28*P^2)-
    MvPolynomial.C c*(x K^42*Q)-MvPolynomial.C d*(x K^56*P)-MvPolynomial.C e*x K^84

def left (l : K) (P : Plane K) := P-MvPolynomial.C l*x K^28
def right (t u : K) (P Q : Plane K) := Q-MvPolynomial.C t*(x K^14*P)-MvPolynomial.C u*x K^42
def tail (v : K) (P Q : Plane K) := Q^2-P^3-MvPolynomial.C v*(x K^56*P)

theorem classify (h : Expansion 2 3 F) (P Q : Plane K) :
    ∃ a b c d e, F 14 P Q = form P Q a b c d e := by
  induction h with
  | base => exact ⟨0,0,0,0,0,by simp [form]⟩
  | @sub G u v k _ hk hw p ih =>
    obtain ⟨a,b,c,d,e,hg⟩ := ih
    have hs : (k = 1 ∧ u = 1 ∧ v = 1) ∨ (k = 2 ∧ u = 2 ∧ v = 0) ∨
        (k = 3 ∧ u = 0 ∧ v = 1) ∨ (k = 4 ∧ u = 1 ∧ v = 0) ∨
        (k = 6 ∧ u = 0 ∧ v = 0) := by omega
    dsimp only
    rw [hg]
    rcases hs with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · exact ⟨a+p,b,c,d,e,by rw [form,form,map_add]; ring⟩
    · exact ⟨a,b+p,c,d,e,by rw [form,form,map_add]; ring⟩
    · exact ⟨a,b,c+p,d,e,by rw [form,form,map_add]; ring⟩
    · exact ⟨a,b,c,d+p,e,by rw [form,form,map_add]; ring⟩
    exact ⟨a,b,c,d,e+p,by rw [form,form,map_add]; ring⟩

theorem complete [CharZero K] (h : Expansion 2 3 F) (hi : First (F 14 P Q) 58 g) :
    ∃ l t u d : K, First (tail d (left l P) (right t u P Q)) 58 g := by
  obtain ⟨a,b,c,v,e,he⟩ := classify h P Q
  let t := a/2
  let u := c/2
  let l := -(b+t^2)/3
  let d := v+2*t*u-3*l^2
  refine ⟨l,t,u,d,?_⟩
  have hh : tail d (left l P) (right t u P Q) =
      F 14 P Q-MvPolynomial.C (-(u^2+l^3+d*l+e))*(x K^84*1) := by
    have h₁ : a = 2*t := by unfold t; ring
    have h₂ : b = -3*l-t^2 := by unfold l; ring
    have h₃ : c = 2*u := by unfold u; ring
    have h₄ : v = d-2*t*u+3*l^2 := by unfold d; ring
    rw [he,h₁,h₂,h₃,h₄]
    simp only [tail,form,left,right,map_mul,map_sub,map_pow,map_ofNat,map_add,map_neg]
    ring
  rw [hh]
  exact hi.subtract (by decide) _ _

theorem equation (P Q : Plane K) (l t u : K) :
    localJac 28 42 (left l P) (right t u P Q) = localJac 28 42 P Q := by
  have hc : ∀ R : Plane K, localJac 42 28 R (x K^28) = 0 :=
    fun R => SixPair.constant_bracket R _ 28
  have hd : localJac 28 42 P (x K^42) = 0 := SixPair.constant_bracket P _ 42
  have he : localJac 28 42 P (x K^14*P) = 0 := by
    have ht := localJac_pad (by decide : (28:ℤ) ≤ 42) 28 P P
    rw [show localJac 28 28 P P = 0 by unfold localJac; ring,mul_zero] at ht
    exact ht
  rw [left,localJac_swap,localJac_sub,localJac_C_mul,hc,mul_zero,sub_zero,localJac_swap,
    neg_neg,right,localJac_sub,localJac_sub,localJac_C_mul,localJac_C_mul,he,hd]
  ring

end J2.NestedSevens
