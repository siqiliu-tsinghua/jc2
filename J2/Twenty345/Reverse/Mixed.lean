module

public import J2.Twenty345.Reverse.Half

/-! # Upper degree bounds for arbitrary mixed minors at both first splits -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Reverse
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

open Poles Minors Residue
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f A : K[X]} {T : ℕ → Plane K}
    {s : Finset K} {m : K → ℕ} {u c : K}
    {w : Weight} {z : K} {r l a d n : ℕ}
variable {I D : Fin n → ℕ} {i : ℕ}

def total (I D : Fin n → ℕ) := (∑ j, I j)+(∑ j, D j)

omit [CharZero K] [IsAlgClosed K] in
theorem ceiling (ht : Moments P Q T) (I D : Fin n → ℕ) :
    (block (forward T 40) I D).det.natDegree ≤ n*126+total I D*6 := by
  rw [Matrix.det_apply']
  apply natDegree_sum_le_of_forall_le
  intro σ _
  let A := block (forward T 40) I D
  have hp : (∏ j, A (σ j) j).natDegree ≤ n*126+total I D*6 := by
    apply (natDegree_prod_le _ _).trans
    refine (Finset.sum_le_sum (g := fun j => 126+(I (σ j)+D j)*6) ?_).trans ?_
    · intro j _
      exact (reflect_entry (ht _) (k := 126+(I (σ j)+D j)*6) (by omega)).1
    rw [Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_add_distrib,Equiv.sum_comp]
    simp [total]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e|e <;> simpa [e] using hp

private theorem price {j p : ℕ} (hw : l = 1 ∨ l = 3)
    (h : Order 20 (2*230-(12-l)*40) (2*345) p j) :
    p*(710-40*l)+(2*l-1)*(p*p) ≤ j := by
  unfold Order at h
  rcases hw with rfl|rfl <;> norm_num at h ⊢ <;> omega

namespace Window
variable (g : Window P Q R f J l)
include g

theorem mixed (ht : Moments P Q T) (hI : ∀ j, I j ≤ d) (hD : ∀ j, D j ≤ d)
    (ha : (block (forward T 40) I D).det.coeff i ≠ 0) :
    ∃ p q : ℕ, p+q = n ∧ 2*i+(2*l-1)*(p*p+q*q) ≤ n*(10+l)+l*total I D := by
  have hi := (le_natDegree_of_ne_zero ha).trans (ceiling ht I D)
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hi
  have hw := g.width
  have he : 12-l+l = 2*6 := by omega
  have hs : Source (invert 6 40 P) (invert 6 60 Q) 230 345 2 :=
    g.table.source g.source (by decide) (by decide) (by decide)
  obtain ⟨hb,hv⟩ := Residue.tilt g.table.first (b := 2) (a := l) g.level he
  have hs' := hs.change (by decide) (by omega : (12-l)*40 ≤ 2*230) hb
  rw [hv] at hs'
  let N := 2*j+n*((12-l)*39)+(n+2*d+1)*(2*230-(12-l)*40)+1
  obtain ⟨k,M,t,hk,hn⟩ := Minors.outside g.table ht (k := 126) (by decide) g.level he
    (by decide) hI hD hj.symm ha N
  change 2*j+n*((12-l)*39) = k+(12-l)*total I D at hk
  have hc : k+(n+2*d+1)*(2*230-(12-l)*40) < N := by unfold N;omega
  obtain ⟨z,hz⟩ := g.pole
  obtain ⟨p,q,b,c,y,w,v,r,H,S,A,B,hp,hh,t₁,t₂,_,_,h₁,h₂⟩ :=
    t.select (k := 20) (l := 20) (by decide) (by decide) hz (by omega) hI hD hn
  have hr := MomentOrder.ratio_of_source hs'
  have hp' := price hw (t₁.order (by decide) hr (by omega)
    (by have := Nat.mul_le_mul_right (2*230-(12-l)*40) (show p+2*d+1 ≤ n+2*d+1 by omega);omega)
    (fun i => hI (y i)) (fun i => hD (w i)) h₁)
  have hq' := price hw (t₂.order (by decide) hr (by omega)
    (by have := Nat.mul_le_mul_right (2*230-(12-l)*40) (show q+2*d+1 ≤ n+2*d+1 by omega);omega)
    (fun i => hI (v i)) (fun i => hD (r i)) h₂)
  refine ⟨p,q,hp,?_⟩
  unfold total at *
  rcases hw with rfl|rfl <;> norm_num at hp' hq' hk ⊢ <;> omega

end Window

end J2.Twenty345.Reverse
