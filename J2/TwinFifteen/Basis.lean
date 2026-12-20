module

public import J2.Minors.AtNode
public import J2.Minors.Permutation

/-! # Six polynomials for the two centres with their first displacements -/

@[expose] public section
noncomputable section
namespace J2.TwinFifteen
open Polynomial Residue Minors

variable {K : Type*} [Field K] 
    {a b u v z : K}

abbrev Index6 := Fin 3 ⊕ Fin 3

def side (a u b v : K) (i : Fin 3) :=
  Cubic.line a u^i.val * Cubic.line b v^3

def basis (a u b v : K) : Index6 → Plane K :=
  Sum.elim (side a u b v) (side b v a u)

theorem side_low (a u b v : K) (i : Fin 3) : Low (side a u b v i) 6 := by
  have hl (z w : K) : Bound (axis 1) (Cubic.line z w) 1 :=
    ((bound_y _ _).sub ((bound_C _ _).mono (by decide))).sub (((bound_x _ _).C_mul _).mono
      (by decide))
  exact (((hl a u).pow i.val).mul ((hl b v).pow 3)).mono (by omega)

theorem basis_low (a u b v : K) (r : Index6) : Low (basis a u b v r) 6 := by
  cases r <;> exact side_low _ _ _ _ _

theorem side_order (h : a ≠ b) (u v : K) (i : Fin 3) :
    OrderAt a u i.val (side a u b v i) ∧ OrderAt b v 3 (side a u b v i) := by
  exact ⟨⟨_,rfl,by simp [Cubic.line,sub_ne_zero.mpr h]⟩,⟨_,mul_comm _ _,by
    simp [Cubic.line,sub_ne_zero.mpr h.symm]⟩⟩

private theorem step {r : K} {L G : K[X]} {n : ℕ}
    (h : a ≠ b)
    (he : (C r+(X-C a)*L)*(X-C b)^3 + (X-C a)^(n+1)*G = 0) :
    r = 0 ∧ L*(X-C b)^3 + (X-C a)^n*G = 0 := by
  have hr := congrArg (eval a) he
  simp [sub_ne_zero.mpr h] at hr
  refine ⟨hr,?_⟩
  rw [hr,map_zero,zero_add,pow_succ' (X-C a) n] at he
  apply (mul_eq_zero.mp (show (X-C a)*(L*(X-C b)^3 + (X-C a)^n*G) = 0 by
    rw [mul_add,← mul_assoc,← mul_assoc,he])).resolve_left
  exact X_sub_C_ne_zero a

private theorem half (h : a ≠ b) (l m : Fin 3 → K)
    (he : (∑ i, C (l i)*border (side a u b v i)) +
      (∑ i, C (m i)*border (side b v a u i)) = 0) (i : Fin 3) : l i = 0 := by
  let G := C (m 0)+C (m 1)*(X-C b)+C (m 2)*(X-C b)^2
  have hu : (C (l 0)+(X-C a)*(C (l 1)+(X-C a)*(C (l 2)+(X-C a)*0)))*(X-C b)^3 +
      (X-C a)^(2+1)*G = 0 := by
    simp only [Fin.sum_univ_succ,Fin.val_zero,Fin.val_succ,Finset.univ_eq_empty,
      Finset.sum_empty,add_zero,side,Cubic.line,map_mul,map_sub,map_pow,border_y,border_x,
      mul_zero,sub_zero,border_C] at he
    dsimp [G]
    convert he using 1
    norm_num
    ring
  obtain ⟨h₀,h₁⟩ := step h hu
  obtain ⟨h₁,h₂⟩ := step (n := 1) h h₁
  have h₂ := (step (n := 0) h h₂).1
  fin_cases i
  · exact h₀
  · exact h₁
  exact h₂

theorem basis_free (h : a ≠ b) (u v : K) : FreeBorder (basis a u b v) := by
  intro c hc
  rw [Fintype.sum_sum_type] at hc
  simp only [basis,Sum.elim_inl,Sum.elim_inr] at hc
  rintro (i|i)
  · exact half h (fun j => c (.inl j)) (fun j => c (.inr j)) hc i
  rw [add_comm] at hc
  exact half h.symm (fun j => c (.inr j)) (fun j => c (.inl j)) hc i

end J2.TwinFifteen
