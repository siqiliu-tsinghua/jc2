module

public import J2.ThreeEightyFour.TwelveEven

/-! # Removing the three common corrections by completing the square -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Twelve
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G : Plane K} {z w a b J v : K} {f L : K[X]} {i j n : ℕ}

variable {F : ℕ → Plane K → Plane K → Plane K} {c : K}

omit [IsAlgClosed K] [CharZero K] in
theorem three_terms (e : Expansion 2 3 F) (P Q : Plane K) :
    ∃ a b c : K, x K^14 ∣ Q^2-P^3-MvPolynomial.C a*(x K^4*(P*Q))-
      MvPolynomial.C b*(x K^8*P^2)-MvPolynomial.C c*(x K^12*Q)-F 4 P Q := by
  induction e with
  | base => exact ⟨0,0,0,by simp⟩
  | @sub G u v k _ hk hu t ih =>
    obtain ⟨a,b,c,H,hH⟩ := ih
    dsimp only
    rcases show (k = 1 ∧ u = 1 ∧ v = 1) ∨ (k = 2 ∧ u = 2 ∧ v = 0) ∨
        (k = 3 ∧ u = 0 ∧ v = 1) ∨ 4 ≤ k by omega with
      ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|hl
    · exact ⟨a+t,b,c,H,by rw [map_add];linear_combination hH⟩
    · exact ⟨a,b+t,c,H,by rw [map_add];linear_combination hH⟩
    · exact ⟨a,b,c+t,H,by rw [map_add];linear_combination hH⟩
    refine ⟨a,b,c,H+MvPolynomial.C t*(x K^(k*4-14)*(P^u*Q^v)),?_⟩
    have hh : x K^(k*4) = x K^14*x K^(k*4-14) := by rw [← pow_add,Nat.add_sub_of_le (by omega)]
    rw [hh]
    linear_combination hH

def adjustP (P : Plane K) (c : K) := P+MvPolynomial.C c*x K^8
def adjustQ (P Q : Plane K) (a b : K) :=
  Q-MvPolynomial.C a*(x K^4*P)-MvPolynomial.C b*x K^12

omit [IsAlgClosed K] in
theorem Lift.adjust (h : Lift P Q) :
    ∃ a b c : K, x K^14 ∣ (adjustQ P Q a b)^2-(adjustP P c)^3 := by
  obtain ⟨F,H,_,_,e,he,_⟩ := h.witness
  obtain ⟨u,v,w,W,hW⟩ := three_terms e P Q
  let a := u/2
  let b := w/2
  let c := (v+a^2)/3
  have ha : u = 2*a := by unfold a; ring
  have hb : w = 2*b := by unfold b; ring
  have hc : v = 3*c-a^2 := by unfold c; ring
  rw [ha,hb,hc,he] at hW
  simp only [map_sub,map_mul,map_ofNat,map_pow] at hW
  refine ⟨a,b,c,W+H+x K^2*P*(2*MvPolynomial.C a*MvPolynomial.C b-3*MvPolynomial.C c^2)+
    x K^10*(MvPolynomial.C b^2-MvPolynomial.C c^3),?_⟩
  unfold adjustP adjustQ
  linear_combination hW

omit [IsAlgClosed K] [CharZero K] in
theorem adjust_source (P Q : Plane K) (a b c : K) :
    localJac 8 12 (adjustP P c) (adjustQ P Q a b) = localJac 8 12 P Q := by
  simp [adjustP,adjustQ,localJac,radial,x]
  ring

end J2.ThreeEightyFour.Twelve
