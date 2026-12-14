module

public import J2.Residue.TripleMoment

/-! # A quadratic weight for the double exterior chart -/

@[expose] public section
noncomputable section
namespace J2.Residue
open Polynomial Poles

variable {K : Type*} [Field K] {P Q R S G : Plane K}
    {m n j p q E F γ : ℕ} {α : K}

theorem Table.power_table (h : Table P Q R m n γ) (hp : 0 < p) (hm : 0 < m)
    (hγ : 0 < γ) (hG : Level (dir 1 γ) G j) :
    ∃ S, Table (P^p) (G*Q) S (p*m) (j+n) γ := by
  apply table (h.monic.pow _) (Nat.mul_pos hp hm) hγ (level_pow h.first p)
  rw [Nat.cast_add,add_mul]
  exact hG.mul h.second

def quadWeight (α : K) := y K * (y K - MvPolynomial.C α * x K)

theorem quad_level (α : K) : Level (dir 1 1) (quadWeight α) 2 :=
  (bound_y K (dir 1 1)).mul ((bound_y K _).sub ((bound_x K _).C_mul α))

open MvPolynomial in
theorem quad_face (α : K) : faceCol (dir 1 1) 2 (quadWeight α) =
    Polynomial.X*(Polynomial.X-Polynomial.C α) := by
  have hy := isWeightedHomogeneous_X K (dir 1 1) 1
  have hx : IsWeightedHomogeneous (dir 1 1) (x K) 1 :=
    isWeightedHomogeneous_X K (dir 1 1) 0
  have hh : IsWeightedHomogeneous (dir 1 1) (quadWeight α) 2 :=
    hy.mul (hy.sub (hx.C_mul α))
  rw [faceCol,hh.weightedHomogeneousComponent_same]
  simp [quadWeight]

theorem Table.double_moment [CharZero K] [IsAlgClosed K] (t : Table P Q R m n 1)
    (s : Source P Q E F 2) (hm : m = 2*E) (hn : n = 2*F)
    (he : 0 < E) (hf : E < F) (h : Data.DoubleSide P m E α)
    (hp : 0 < p) (hq : p*E+q = F)
    (g : Table (P^p) (quadWeight α*Q) S (p*m) (2+n) 1) :
    entry S (q+2) (p*m-1) = 0 := by
  have h₁ : p*m = 2*(p*E) := by rw [hm,mul_left_comm]
  have h₂ := Nat.mul_pos hp he
  have hd : q+2+(q+1)+(p*m-1)*1 = (2+n)*1 := by omega
  have hc : (2:ℤ) ≤ (E:ℤ)+F := by omega
  rcases h with ⟨rfl,h⟩|⟨ha,h₀,h₁'⟩
  · have hg : Level (dir 2 1) (quadWeight (0:K)) 2 := by
      simp only [quadWeight,map_zero,zero_mul,sub_zero]
      exact (bound_y K (dir 2 1)).mul (bound_y K _)
    have hl : 2*F-1+1*2 = 2*(q+1)+1*(p*m-1) := by omega
    apply t.weighted_kill g s hc (L := E) (H := F) (by omega) (by omega) (by omega)
      (a := 1) (b := 2) (quad_level _) hg h (by decide) (by decide) hp (by omega) hd hl
      (by decide) (by omega) (k := 0) (by omega)
    exact .inl (by omega)
  have hl : q+1+0*2 = 1*(q+1)+0*(p*m-1) := by omega
  apply t.weighted_kill g s hc (L := E) (H := F) (by omega) (by omega) (by omega)
    (a := 1) (b := 1) (quad_level _) (quad_level _) t.first (by decide) (by decide) hp (by omega)
    hd hl (by decide) (by omega) (k := E) (by omega)
  refine .inr ⟨by omega,fun z => ?_⟩
  simp only [Nat.cast_one,Nat.cast_ofNat,mul_one,quad_face,eval_mul,eval_sub,eval_X,eval_C]
  by_cases hz : z = 0
  · simp [hz,h₀]
  by_cases hz' : z = α
  · simp [hz',h₁']
  have hv : idx 0 m ∈ P.support := MvPolynomial.mem_support_iff.mpr
    (by rw [← border_coeff,t.monic.border_top]; exact one_ne_zero)
  have ht : (faceCol (dir 1 1) m P).natDegree = m := by
    simpa using (show Level (dir 1 1) P m from t.first).faceCol_degree hv (by decide) (by decide)
  have hnz : faceCol (dir 1 1) m P ≠ 0 := fun hx => by
    rw [hx,natDegree_zero] at ht
    omega
  have h₃ := three_orders hnz hz hz' ha.symm
  exact ⟨by omega,fun hx => by omega⟩

end J2.Residue
