module

public import J2.Residue.WeightedKill
public import J2.Poles.SmallSector
public import J2.OneFifty.Endgame

/-! # A first exterior moment at triple height -/

@[expose] public section
noncomputable section
namespace J2.Residue
open Polynomial Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R S : Plane K} {E F m n p q : ℕ} {z : K}

open MvPolynomial in
theorem face_y (K : Type*) [Field K] (w : Weight) :
    faceCol w (w 1) (y K) = Polynomial.X := by
  rw [faceCol,(isWeightedHomogeneous_X K w 1).weightedHomogeneousComponent_same,col_y]

theorem Table.triple_moment (t : Table P Q R m n 1) (s : Source P Q E F 2)
    (hm : m = 3*E) (hn : n = 3*F) (he : 0 < E) (hf : E < F)
    (h : Data.TripleSide P m E) (hp : 0 < p) (hq : p*E+q = F)
    (g : Table (P^p) (y K*Q) S (p*m) (1+n) 1) :
    entry S (q+1) (p*m-1) = 0 := by
  have h₁ : p*m = 3*(p*E) := by rw [hm,mul_left_comm]
  have h₂ := Nat.mul_pos hp he
  have hd : q+1+(2*q+1)+(p*m-1)*1 = (1+n)*1 := by omega
  have hc : (2:ℤ) ≤ (E:ℤ)+F := by omega
  have hy (b a : ℕ) : Level (dir b a) (y K) 1 := by
    rw [Level,Nat.cast_one,one_mul]
    exact bound_y K _
  have hv : idx 0 m ∈ P.support := MvPolynomial.mem_support_iff.mpr
    (by rw [← border_coeff,t.monic.border_top]; exact one_ne_zero)
  rcases h with h|h
  · have hl : 6*q+p*m+1+1*1 = 3*(2*q+1)+1*(p*m-1) := by omega
    apply t.weighted_kill g s hc (L := 2*E) (H := 2*F) (by omega) (by omega)
      (by omega) (hy _ _) (hy 3 2) h (by decide) (by decide) hp (by omega)
      hd hl (by decide) (by omega) (k := m) (by omega)
    refine .inr ⟨by omega,fun z => ?_⟩
    have hh := h.faceCol_degree hv (by decide) (by decide)
    have ht : (faceCol (dir 3 2) (↑m*2) P).natDegree = m := hh
    refine ⟨(order_le_degree _ z).trans_eq ht,fun hz => ?_⟩
    have hz' : z = 0 := by
      by_contra hne
      have := (nonintegral_gap (w := dir 3 2) (by decide)
        (P := P) (A := ↑m*2)).order_bound hne
      change (faceCol (dir 3 2) (↑m*2) P).rootMultiplicity z = m at hz
      rw [hz,ht] at this
      omega
    rw [hz']
    exact (congrArg (eval (0:K)) (face_y K (dir 3 2))).trans eval_X
  have hl : 2*q+1+0*1 = 1*(2*q+1)+0*(p*m-1) := by omega
  apply t.weighted_kill g s hc (L := 2*E) (H := 2*F) (by omega) (by omega)
    (by omega) (hy _ _) (hy 1 1) t.first (by decide) (by decide) hp (by omega)
    hd hl (by decide) (by omega) (k := 2*E) (by omega)
  refine .inr ⟨by rw [mul_left_comm p]; omega,fun z => ?_⟩
  simp only [Nat.cast_one,mul_one]
  by_cases hz : z = 0
  · rw [hz,h]
    exact ⟨le_rfl,fun _ => (congrArg (eval (0:K)) (face_y K (dir 1 1))).trans eval_X⟩
  have hd' : (faceCol (dir 1 1) m P).natDegree = m := by
    simpa using (show Level (dir 1 1) P m from t.first).faceCol_degree hv (by decide) (by decide)
  have ha : faceCol (dir 1 1) m P ≠ 0 := fun hx => by
    rw [hx,natDegree_zero] at hd'
    omega
  have h₃ := other_order ha h hz
  exact ⟨by omega,fun hx => by omega⟩

end J2.Residue
