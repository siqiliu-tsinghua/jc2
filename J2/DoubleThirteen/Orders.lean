module

public import J2.DoubleThirteen.Remainders
public import J2.Minors.Cost

/-! # A strict bound for the reverse groups of orders ten, two and two -/

@[expose] public section
noncomputable section
namespace J2.DoubleThirteen
open Polynomial Residue
open scoped Classical

variable {K : Type*} [Field K]
  {P Q U V H G R S T B : Plane K} {f g L F D A W C₀ : K[X]} {a b z J v w u κ t : K}
  {i j l k m n p q d N : ℕ}

open Minors Moment MomentOrder

variable [CharZero K] [IsAlgClosed K] {M : ℕ → K[X]}

theorem reverse_zero (ht : Minors.Table P Q P 14 1100 3 M)
    (hs : Ratio P Q 66 99 5) (hz : (border P).rootMultiplicity 0 = 10)
    (hl : ∀ z : K, z ≠ 0 → (border P).rootMultiplicity z ≤ 2)
    (hn : 2 ≤ n) (hn' : n ≤ 4) :
    (principalDet M n).coeff (n*40+((∑ r : Fin n, r.val)+(∑ s : Fin n, s.val))*5) = 0 := by
  let I := (Fin.val : Fin n → ℕ)
  let k := n*40+((∑ r : Fin n, r.val)+(∑ s : Fin n, s.val))*5
  have hsum : n = 2 ∧ k = 90 ∨ n = 3 ∧ k = 150 ∨ n = 4 ∧ k = 220 := by
    dsimp only [k]
    interval_cases n <;> simp [Fin.sum_univ_succ]
  have hi : ∀ r, I r ≤ 3 := fun r => by dsimp [I]; omega
  by_contra he
  obtain ⟨p,q,j,l,r,s,u,v,D,G,A,H,hp,hj,td,tg,_,hg,hd,he⟩ :=
    ht.select (k := 10) (l := 4) (by decide) (by decide) hz (by omega : k < 1100) hi hi he
  have h₁ := td.order (by decide) hs (by decide) (by omega)
    (fun a => hi (r a)) (fun b => hi (s b)) hd
  have h₂ := tg.cost (n := 33) (by decide) hs (by decide) (by omega)
    (fun a => hi (u a)) (fun b => hi (v b)) he (fun z hm => by
      by_cases hn : z = 0
      · subst z
        rw [rootMultiplicity_eq_zero hg] at hm
        omega
      have := hl z hn
      omega)
  unfold Minors.Order at h₁
  have : p ≤ 4 := by omega
  interval_cases p <;> norm_num at h₁ <;> omega

theorem table_false (t : Residue.Table P Q R 14 21 5)
    (hg : (border Q).natDegree = 21)
    (hθ : (GD.theta 3 2 (border P) (border Q)).natDegree = 3)
    (hs : Moment.Order (invert 5 14 P) (invert 5 21 Q) 66 99 5)
    (hz : (border (invert 5 14 P)).rootMultiplicity 0 = 10)
    (hl : ∀ z : K, z ≠ 0 → (border (invert 5 14 P)).rootMultiplicity z ≤ 2) : False := by
  choose T ht using moment_table t (by decide) (by decide)
  apply exclude ht t.monic.border_degree hg hθ
  intro n hn hn'
  have hr : Ratio (invert 5 14 P) (invert 5 21 Q) 66 99 5 := by
    exact Power.as_ratio ⟨_,99,1,by rw [pow_one],rfl,hs⟩
  have hh := reverse_zero (reverse_table t ht) hr hz hl hn hn'
  unfold principalDet at hh ⊢
  rw [← mirror ht (k := 40) (by decide),coeff_reflect,revAt_le le_rfl,Nat.sub_self] at hh
  exact hh

end J2.DoubleThirteen
