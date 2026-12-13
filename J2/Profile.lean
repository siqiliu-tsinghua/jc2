module

public import J2.Horizontal

/-!
# Projecting a face to one variable

On the support of a homogeneous form the exponent of one variable
determines that of the other whenever the latter weight is nonzero.
-/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2

variable {K : Type*} [Field K] {P Q : Plane K} {w : Weight} {a : ℤ} {i j : Fin 2}
  {m n : Exponent} {k : ℕ}

def profile (i : Fin 2) : Plane K →ₐ[K] Polynomial K :=
  aeval fun j : Fin 2 => if j = i then Polynomial.X else 1

abbrev col : Plane K →ₐ[K] Polynomial K := profile 1

theorem profile_zero : profile 0 (K := K) = row := rfl

@[simp] theorem col_x : col (x K) = 1 := by simp [col,profile,x]
@[simp] theorem col_y : col (y K) = Polynomial.X := by simp [col,profile,y]
@[simp] theorem col_C (c : K) : col (C c : Plane K) = Polynomial.C c := aeval_C _ _

theorem profile_monomial (i : Fin 2) (m : Exponent) (c : K) :
    profile i (monomial m c) = Polynomial.C c * Polynomial.X ^ m i := by
  rw [monomial_pair]
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl|rfl
  · simp [profile_zero]
  · change col _ = _
    simp

theorem exp_ext_weight (hij : i ≠ j) (hw : w j ≠ 0) (h : wt w m = wt w n)
    (hi : m i = n i) : m = n := by
  rw [wt_pair,wt_pair] at h
  have hc : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by omega
  rcases hc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [hi,add_right_inj] at h
    exact exp_ext hi (Nat.cast_injective (mul_right_cancel₀ hw h))
  · rw [hi,add_left_inj] at h
    exact exp_ext (Nat.cast_injective (mul_right_cancel₀ hw h)) hi

theorem profile_coeff (h : IsWeightedHomogeneous w P a)
    (hij : i ≠ j) (hw : w j ≠ 0) (hm : wt w m = a) :
    (profile i P).coeff (m i) = P.coeff m := by
  induction h using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q _ _ hp hq =>
    simp only [map_add,Polynomial.coeff_add,hp,hq,AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
  | monomial n c hn =>
    change wt w n = a at hn
    have he : n = m ↔ m i = n i :=
      ⟨fun h => by rw [h],fun h => exp_ext_weight hij hw (hn.trans hm.symm) h.symm⟩
    rw [profile_monomial,Polynomial.coeff_C_mul_X_pow,coeff_monomial]
    simp only [he]

theorem profile_hit (h : (profile i P).coeff k ≠ 0) :
    ∃ m ∈ P.support, m i = k := by
  by_contra! hn
  apply h
  rw [P.as_sum,map_sum,Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro m hm
  rw [profile_monomial,Polynomial.coeff_C_mul_X_pow,ite_eq_right (Ne.symm (hn m hm))]

theorem profile_mem (h : IsWeightedHomogeneous w P a)
    (hij : i ≠ j) (hw : w j ≠ 0) (hm : m ∈ P.support) :
    (profile i P).coeff (m i) ≠ 0 := by
  rw [profile_coeff h hij hw (wt_eq_of_mem h hm)]
  exact mem_support_iff.mp hm

theorem profile_ne (h : IsWeightedHomogeneous w P a)
    (hij : i ≠ j) (hw : w j ≠ 0) (hp : P ≠ 0) :
    profile i P ≠ 0 := by
  obtain ⟨m,hm⟩ := support_nonempty.mpr hp
  exact fun he => profile_mem h hij hw hm (by rw [he]; simp)

theorem profile_top (h : IsWeightedHomogeneous w P a)
    (hij : i ≠ j) (hw : w j ≠ 0) (hp : P ≠ 0) :
    Top (axis i) P (profile i P).natDegree := by
  have hn := profile_ne h hij hw hp
  obtain ⟨m,hm,he⟩ := profile_hit (show (profile i P).coeff (profile i P).natDegree ≠ 0
    from Polynomial.leadingCoeff_ne_zero.mpr hn)
  apply top_of_mem _ hm (by rw [wt_axis,he])
  intro n hn
  rw [wt_axis]
  exact Int.ofNat_le.mpr (Polynomial.le_natDegree_of_ne_zero (profile_mem h hij hw hn))

theorem profile_bottom (h : IsWeightedHomogeneous w P a)
    (hij : i ≠ j) (hw : w j ≠ 0) (hp : P ≠ 0) :
    Top (-axis i) P (-(↑(profile i P).natTrailingDegree)) := by
  have hn := profile_ne h hij hw hp
  obtain ⟨m,hm,he⟩ := profile_hit (Polynomial.coeff_natTrailingDegree_ne_zero.mpr hn)
  apply top_of_mem _ hm (by rw [wt_neg,wt_axis,he])
  intro n hn
  rw [wt_neg,wt_axis,neg_le_neg_iff]
  exact Int.ofNat_le.mpr
    (Polynomial.natTrailingDegree_le_of_ne_zero (profile_mem h hij hw hn))

theorem profile_injective (h : IsWeightedHomogeneous w P a) (h' : IsWeightedHomogeneous w Q a)
    (hij : i ≠ j) (hw : w j ≠ 0) (he : profile i P = profile i Q) : P = Q := by
  by_contra hn
  exact profile_ne (h.sub h') hij hw (sub_ne_zero.mpr hn) (by rw [map_sub,he,sub_self])

theorem col_deriv (P : Plane K) : col (pderiv 1 P) = Polynomial.derivative (col P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp,hq]
  | mul_X p i ih =>
    rw [pderiv_mul,map_add,map_mul,map_mul,map_mul,Polynomial.derivative_mul,ih]
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl|rfl
    · simp [show col (X 0 : Plane K) = 1 from col_x]
    · simp [show col (X 1 : Plane K) = Polynomial.X from col_y]

theorem col_subst (P Q : Plane K) :
    col (subst (x K) Q P) = (col P).comp (col Q) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq,Polynomial.add_comp]
  | mul_X p i ih =>
    rw [map_mul,map_mul,map_mul,ih,Polynomial.mul_comp]
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl|rfl
    · change _ * col (subst _ _ (x K)) = _ * (col (x K)).comp _
      simp
    · change _ * col (subst _ _ (y K)) = _ * (col (y K)).comp _
      simp

end J2
