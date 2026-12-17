module

public import J2.CommonRow.Select

/-! # Homogeneous Weierstrass form for a common expansion of type (2, 3) -/

@[expose] public section
noncomputable section
namespace J2.CommonRow
open MvPolynomial Residue

variable {K : Type*} [Field K] {P Q T S U V W : Plane K}
    {a b c d u v t r z J : K} {f g : Polynomial K} {m n e k i j : ℕ}
    {F : ℕ → Plane K → Plane K → Plane K}

def cubic (P Q A : Plane K) (a b c d e : K) :=
  Q^2-P^3+C a*A*P*Q+C b*A^2*P^2+C c*A^3*Q+C d*A^4*P+C e*A^6

theorem Expansion.cubic_form (h : Expansion 2 3 F) (m : ℕ) (P Q : Plane K) :
    ∃ a b c d e : K, F m P Q = cubic P Q (x K^m) a b c d e := by
  induction h with
  | base => exact ⟨0,0,0,0,0,by simp [cubic]⟩
  | @sub F u v k _ hk he t ih =>
    obtain ⟨a,b,c,d,e,hh⟩ := ih
    dsimp only
    rw [hh,Nat.mul_comm k,pow_mul]
    have : (u = 1 ∧ v = 1 ∧ k = 1) ∨ (u = 2 ∧ v = 0 ∧ k = 2) ∨ (u = 0 ∧ v = 1 ∧ k = 3) ∨
        (u = 1 ∧ v = 0 ∧ k = 4) ∨ (u = 0 ∧ v = 0 ∧ k = 6) := by omega
    rcases this with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · exact ⟨a-t,b,c,d,e,by unfold cubic; rw [map_sub]; ring⟩
    · exact ⟨a,b-t,c,d,e,by unfold cubic; rw [map_sub]; ring⟩
    · exact ⟨a,b,c-t,d,e,by unfold cubic; rw [map_sub]; ring⟩
    · exact ⟨a,b,c,d-t,e,by unfold cubic; rw [map_sub]; ring⟩
    exact ⟨a,b,c,d,e-t,by unfold cubic; rw [map_sub]; ring⟩

variable [CharZero K]

theorem Expansion.weierstrass (h : Expansion 2 3 F) (m : ℕ) (P Q : Plane K) :
    ∃ i j s l v : K, F m P Q =
      (Q+C i*x K^m*P+C j*x K^(m*3))^2-(P+C s*x K^(m*2))^3+
        C l*x K^(m*4)*(P+C s*x K^(m*2))+C v*x K^(m*6) := by
  obtain ⟨a,b,c,d,e,he⟩ := h.cubic_form m P Q
  let i := a/2
  let j := c/2
  let s := (i^2-b)/3
  let l := d-2*i*j+3*s^2
  refine ⟨i,j,s,l,e-j^2+s^3-l*s,?_⟩
  have ha : (C a : Plane K) = 2*C i := by rw [show a = 2*i from by unfold i; ring,map_mul,map_ofNat]
  have hc : (C c : Plane K) = 2*C j := by rw [show c = 2*j from by unfold j; ring,map_mul,map_ofNat]
  have hb : (C b : Plane K) = C i^2-3*C s := by
    rw [show b = i^2-3*s from by unfold s; ring,map_sub,map_mul,map_ofNat,map_pow]
  rw [he]
  unfold cubic l
  simp only [map_mul,map_add,map_pow,map_sub,map_ofNat,ha,hb,hc,pow_mul]
  ring

end J2.CommonRow
