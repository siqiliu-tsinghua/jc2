module

public import J2.AxisFour.Critical
public import J2.CommonRow.Global
public import J2.Residue.Terminal

/-! # Completing the square and cube on the original axis -/

@[expose] public section
noncomputable section
namespace J2.AxisFour
open Polynomial

variable {K : Type*} [Field K] [CharZero K] {p q T r A B D w : K[X]} {c : K} {k : ℕ}
variable {a b d e z : K} {P Q H : Plane K} {i j n u v D₀ m : ℕ}
    {F : ℕ → Plane K → Plane K → Plane K}

/-- No common critical point can occur on the restriction of a Keller
pair, even after independently rescaling the two outputs. -/
def Regular (p q : K[X]) : Prop :=
  ∀ z, (derivative p).eval z = 0 → (derivative q).eval z ≠ 0

omit [CharZero K] in
theorem regular (h : Keller P Q) (ha : a ≠ 0) (hb : b ≠ 0) :
    Regular (border (MvPolynomial.C a*P)) (border (MvPolynomial.C b*Q)) := by
  obtain ⟨J,hn,hj⟩ := h
  intro z hp hq
  simp [derivative_mul,ha] at hp
  simp [derivative_mul,hb] at hq
  have he := congrArg (fun T => (border T).eval z) hj
  simp [jac,border_dy,hp,hq,hn.symm] at he

omit [CharZero K] in
theorem form (h : CommonRow.Expansion 2 3 F) (P Q : Plane K) :
    ∃ a b d e c : K, border (F 0 P Q) =
      (border Q)^2-(border P)^3-C a*border P*border Q-C b*(border P)^2-
        C d*border Q-C e*border P-C c := by
  induction h with
  | base => exact ⟨0,0,0,0,0,by simp⟩
  | @sub F i j k _ hk he α ih =>
    obtain ⟨a,b,d,e,c,ht⟩ := ih
    simp only [mul_zero,pow_zero,one_mul,map_sub,map_mul,border_C,map_pow,ht]
    have h : (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨
        (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 0) := by omega
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨a+α,b,d,e,c,by rw [map_add]; ring⟩
    · exact ⟨a,b+α,d,e,c,by rw [map_add]; ring⟩
    · exact ⟨a,b,d+α,e,c,by rw [map_add]; ring⟩
    · exact ⟨a,b,d,e+α,c,by rw [map_add]; ring⟩
    exact ⟨a,b,d,e,c+α,by rw [map_add]; ring⟩

theorem normal (p q : K[X]) (a b d e c : K) :
    ∃ A B U V W : K,
      (q-C A*p-C B)^2-(p+C U)^3-C V*(p+C U) =
        (q^2-p^3-C a*p*q-C b*p^2-C d*q-C e*p-C c) + C W := by
  let A := a/2
  let B := d/2
  let U := (b+A^2)/3
  let V := e+2*A*B-3*U^2
  refine ⟨A,B,U,V,c+B^2-U^3-V*U,?_⟩
  rw [show a = 2*A by unfold A; ring,show d = 2*B by unfold B; ring,
    show b = 3*U-A^2 by unfold U; ring,show e = V-2*A*B+3*U^2 by unfold V; ring]
  simp only [map_add,map_sub,map_mul,map_pow,map_ofNat]
  ring

theorem cannot [IsAlgClosed K] (hp : (border P).natDegree = 2*k)
    (hq : (border Q).natDegree = 3*k) (hk : k = 2 ∨ k = 4)
    (hr : Regular (border P) (border Q)) (h : CommonRow.Expansion 2 3 F)
    (hd : (border (F 0 P Q)).natDegree ≤ k) : False := by
  obtain ⟨a,b,d,e,c,he⟩ := form h P Q
  obtain ⟨A,B,U,V,W,hw⟩ := normal (border P) (border Q) a b d e c
  rw [← he] at hw
  have dp : (border P+C U).natDegree = 2*k := by
    rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_C]; omega),hp]
  have dq : (border Q-C A*border P-C B).natDegree = 3*k := by
    have ht := natDegree_C_mul_le A (border P)
    have hd' := natDegree_sub_eq_left_of_natDegree_lt
      (show (C A*border P).natDegree < (border Q).natDegree by omega)
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_C]; omega),hd',hq]
  obtain ⟨z,hz,ht⟩ := critical (c := V) dp dq hk (by
    rw [hw]; exact (natDegree_add_le ..).trans (by rw [natDegree_C]; omega))
  simp at hz
  exact hr z hz (by simpa [derivative_mul,hz] using ht)

end J2.AxisFour
