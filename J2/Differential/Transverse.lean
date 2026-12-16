module

public import J2.Residue.Terminal
public import J2.Univariate.Orders

/-! # Transverse derivatives at a light root -/

@[expose] public section
noncomputable section
namespace J2.Differential
open Polynomial

variable {K : Type*} [Field K] {P Q S G : Plane K} {n m : ℕ}

open MvPolynomial (pderiv pderiv_comm pderiv_mul)

/-- Numerator of the derivative with respect to P of G/Hⁿ, with H = jac P S. -/
def nextRow (P S G : Plane K) (n : ℕ) : Plane K :=
  jac P S * jac G S - n * G * jac (jac P S) S

def defect (P S G : Plane K) (n : ℕ) : Plane K :=
  jac P S * jac P G - n * G * jac P (jac P S)

theorem chain (P G S : Plane K) :
    jac (jac P G) S = jac (jac P S) G + jac P (jac G S) := by
  simp only [jac,map_sub,pderiv_mul]
  rw [pderiv_comm 0 1 P,pderiv_comm 0 1 G,pderiv_comm 0 1 S]
  ring

theorem plucker (P S H G : Plane K) :
    jac P S * jac H G = jac H S * jac P G - jac P H * jac G S := by
  unfold jac
  ring

theorem descend (P S G : Plane K) (n : ℕ) :
    defect P S (nextRow P S G n) (n+2) =
    jac P S * jac (defect P S G n) S - (n+2 : Plane K)*jac (jac P S) S*defect P S G n := by
  have hr (P S : Plane K) : jac P (n * S) = n * jac P S := by simp [jac]; ring
  have hl (P S : Plane K) : jac ((n : Plane K) * P) S = n * jac P S := by simp [jac]; ring
  unfold nextRow defect
  rw [jac_sub_right,jac_mul_right,jac_mul_right,hr,jac_sub_left,jac_mul_left,jac_mul_left,hl,
    chain P G,chain P (jac P S),jac_self,Nat.cast_add,Nat.cast_ofNat]
  linear_combination -jac P S * plucker P S (jac P S) G

theorem drop_order (h : x K^(m+1) ∣ defect P S G n) :
    x K^m ∣ defect P S (nextRow P S G n) (n+2) := by
  rw [descend]
  refine dvd_sub (dvd_mul_of_dvd_right ?_ _) (dvd_mul_of_dvd_right ((pow_dvd_pow _ (by omega : m ≤ m+1)).trans h) _)
  obtain ⟨L,hl⟩ := h
  rw [hl,jac_mul_left,jac_pow_left,Nat.add_sub_cancel]
  exact dvd_add (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)
    (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)

theorem read_next (h : x K^(m+1) ∣ defect P S G n) :
    derivative (border P) * border (nextRow P S G n) =
      border (jac P S) * (border (jac P S)*derivative (border G) -
        n*border G*derivative (border (jac P S))) := by
  have hd : border (defect P S G n) = 0 := by
    obtain ⟨L,hl⟩ := h
    simp [hl]
  have he : pderiv 1 P * nextRow P S G n =
      jac P S * (jac P S*pderiv 1 G - n*G*pderiv 1 (jac P S)) -
        pderiv 1 S * defect P S G n := by
    unfold defect nextRow
    simp only [jac]
    ring
  simpa only [map_mul,map_natCast,map_sub,border_dy,hd,mul_zero,sub_zero] using congrArg border he

variable [CharZero K] {f h k a : K[X]}

theorem degree_step (hf : f ≠ 0) (hh : h ≠ 0) (hk : k ≠ 0)
    (hne : k.natDegree ≠ n*h.natDegree)
    (he : f*a = h*(h*derivative k-n*k*derivative h)) :
    a ≠ 0 ∧ f.natDegree+a.natDegree ≤ h.natDegree +
      max (h.natDegree+(k.natDegree-1)) (k.natDegree+(h.natDegree-1)) := by
  have ha : a ≠ 0 := by
    intro hz
    rw [hz,mul_zero,eq_comm,mul_eq_zero] at he
    have hu : RowRel 1 n h k := by
      unfold RowRel
      simpa only [Int.cast_natCast,Int.cast_one,one_mul] using sub_eq_zero.mp (he.resolve_left hh)
    by_cases hd : 0 < h.natDegree
    · have := hu.degrees (by decide) hh hk hd
      apply hne
      rw [one_mul] at this
      exact_mod_cast this
    have hz' := Nat.eq_zero_of_not_pos hd
    rw [derivative_eq_zero.mpr hz',mul_zero,sub_zero] at he
    have ht := (mul_eq_zero.mp (he.resolve_left hh)).resolve_left hh
    exact hne (by rw [derivative_eq_zero.mp ht,hz',mul_zero])
  refine ⟨ha,?_⟩
  rw [← natDegree_mul hf ha,he]
  refine natDegree_mul_le.trans (Nat.add_le_add_left ?_ _)
  apply (natDegree_sub_le _ _).trans
  apply max_le_max
  · exact natDegree_mul_le.trans (by rw [natDegree_derivative])
  · refine natDegree_mul_le.trans (Nat.add_le_add ?_ (by rw [natDegree_derivative]))
    exact natDegree_mul_le.trans (by simp)

/-- The first three transverse derivatives of Q cannot all have polynomial
numerators if the transverse speed of P has degree at most one. -/
theorem transverse (hp : (border P).natDegree = 6) (hq : (border Q).natDegree = 10)
    (hj : x K^3 ∣ jac P Q) (hh : border (jac P S) ≠ 0) :
    2 ≤ (border (jac P S)).natDegree := by
  have h₀ : x K^3 ∣ defect P S Q 0 := by
    simp only [defect,Nat.cast_zero,zero_mul,sub_zero]
    exact dvd_mul_of_dvd_right hj _
  have h₁ := drop_order h₀
  have h₂ := drop_order h₁
  have hd : (derivative (border P)).natDegree = 5 := by rw [natDegree_derivative,hp]
  have hd' : (derivative (border Q)).natDegree = 9 := by rw [natDegree_derivative,hq]
  have hf := ne_zero_of_natDegree_gt (show 0 < (derivative (border P)).natDegree by omega)
  have hg := ne_zero_of_natDegree_gt (show 0 < (derivative (border Q)).natDegree by omega)
  have he := read_next h₀
  rw [Nat.cast_zero,zero_mul,zero_mul,sub_zero] at he
  have hk := right_ne_zero_of_mul (he.symm ▸ mul_ne_zero hh (mul_ne_zero hh hg) :
    derivative (border P) * border (nextRow P S Q 0) ≠ 0)
  have hdeg := congrArg natDegree he
  rw [natDegree_mul hf hk,natDegree_mul hh (mul_ne_zero hh hg),natDegree_mul hh hg] at hdeg
  have ha := (read_next h₁)
  have hb := (read_next h₂)
  obtain ⟨hA',hA⟩ := degree_step hf hh hk (by omega) ha
  by_contra! ht
  obtain ⟨_,hB⟩ := degree_step hf hh hA' (by omega) hb
  omega

end J2.Differential
