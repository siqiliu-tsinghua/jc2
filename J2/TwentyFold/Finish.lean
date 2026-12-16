module

public import J2.TwentyFold.Corner

/-! # The five moments force both prohibited gaps of the terminal jet -/

@[expose] public section
noncomputable section
namespace J2.TwentyFold
open Polynomial Residue GD Minors

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V R : Plane K} {f g : K[X]} {z J a u : K} {i j m n : ℕ} {w : Weight}

variable {T : ℕ → Plane K} {b v : K}
variable {A B S : K[X]} {c L : K} {k : ℕ}

theorem Split.vanish (h : Split P Q R f z J) (t : Moments P Q T)
    (ha : Angle (localize z u P) (localize z u Q)) (hj : j ≤ 4) :
    forward T 54 j = 0 := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have hz (l : ℕ) (hl : l < j) := ih l hl (by omega)
    have hd := h.ceiling t hj hz
    ext i
    rw [coeff_zero]
    by_cases hi : cutoff j ≤ i
    · exact coeff_eq_zero_of_natDegree_lt (hd.trans_le hi)
    obtain ⟨m,n,rfl,hm,hn,hi',hw⟩ : ∃ m n, j = m+n ∧ m ≤ 3 ∧ n ≤ 1 ∧ i ≤ 30+2*n ∧
        3*i < 84+4*m := by
      unfold cutoff at hi
      have hb : i ≤ 30 ∨ 3 ≤ j := by split at hi <;> omega
      by_cases hs : j ≤ 2
      · exact ⟨j,0,rfl,by omega,by decide,by omega,by split at hi <;> omega⟩
      exact ⟨j-1,1,by omega,by omega,le_rfl,by split at hi <;> omega,by split at hi <;> omega⟩
    exact ha.below (h.value t hz _ hn hi') hm hw

theorem Split.impossible (h : Split P Q R f z J) : False := by
  obtain ⟨u,ha⟩ := h.toSide.angle
  obtain ⟨T,t⟩ := h.rows
  have hv {m n i : ℕ} (hj : m+n ≤ 4) (hn : n ≤ 1) (hi : i ≤ 30+2*n) :
      Value (localize z u P) (y K^m*(branchY z u^n*localize z u Q)) 40 200 i 0 := by
    have he := h.value t (fun l hl => h.vanish t ha (hl.le.trans hj)) u hn hi
    rwa [h.vanish t ha hj,coeff_zero] at he
  obtain ⟨A,B,c,L,hT⟩ := ha.term
  obtain ⟨S,hS,hd⟩ := jet_truncate 1 (by decide : 0 < 2) (by decide : 0 < 9) hT.jet.base
  exact gap hT hS hd (ha.missing hT (hv (m := 0) (n := 0) (i := 28) (by decide)
    (by decide) (by decide)) h.zn (by decide) (by decide) (by decide) hS)
    (ha.missing hT (hv (m := 3) (n := 1) (i := 32) (by decide)
      (by decide) (by decide)) h.zn (by decide) (by decide) (by decide) hS)

theorem branch (h : Branch P Q H z 108 2 3 81 27 4 1 27 3 20) : False := by
  obtain ⟨_,_,_,_,_,g,h₀⟩ := input h
  obtain ⟨_,_,g',h₁⟩ := g.descend (l := 5) (by decide) (by decide) h₀
  obtain ⟨_,_,_,hs⟩ := g'.split h₁
  exact hs.impossible

end J2.TwentyFold
