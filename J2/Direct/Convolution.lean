module

public import J2.Direct.Normalize

/-! # Coefficients of the four differential equations in §3.5 -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.Direct

variable {K : Type*} [Field K] {P Q W : Plane K} {μ : K} {k : ℕ}

/-- Coefficient j of the product of a with the derivative of b. -/
def mix (a b : ℕ → K) (j : ℕ) : K :=
  ∑ l ∈ Finset.range (j+1), a l * (b (j-l+1)*((↑(j-l:ℕ):K)+1))

def linear : ℕ → K := fun i => if i = 1 then 1 else 0

@[simp] theorem mix_left (a : ℕ → K) (j : ℕ) : mix linear a j = j*a j := by
  cases j with
  | zero => simp [mix,linear]
  | succ j =>
    rw [mix,Finset.sum_eq_single_of_mem 1 (Finset.mem_range.mpr (by omega))]
    · simp [linear,mul_comm]
    · intro b _ h
      simp [linear,h]

@[simp] theorem mix_right (a : ℕ → K) (j : ℕ) : mix a linear j = a j := by
  rw [mix,Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr (by omega))]
  · simp [linear]
  · intro b hb h
    rw [Finset.mem_range] at hb
    simp [linear,show j-b ≠ 0 by omega]

@[simp] theorem mix_nil (a : ℕ → K) (j : ℕ) : mix 0 a j = 0 := by simp [mix]
@[simp] theorem mix_nil' (a : ℕ → K) (j : ℕ) : mix a 0 j = 0 := by simp [mix]

theorem mix_scale (a b : ℕ → K) (j : ℕ) (c d : K) :
    mix (fun i => c*a i) (fun i => d*b i) j = c*d*mix a b j := by
  rw [mix,mix,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

def flow (P Q : Plane K) (i j : ℕ) :=
  ∑ l ∈ Finset.range (i+1), ((l:K)+1)*mix (entry P (l+1)) (entry Q (i-l)) j

theorem entry_flow (P Q : Plane K) (i j : ℕ) :
    entry (pderiv 0 P*pderiv 1 Q) i j = flow P Q i j := by
  rw [entry_mul,flow]
  apply Finset.sum_congr rfl
  intro l _
  rw [mix,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [entry_dx,entry_dy]
  ring

theorem jac_flow (P Q : Plane K) (i j : ℕ) :
    entry (jac P Q) i j = flow P Q i j-flow Q P i j := by
  rw [jac,mul_comm (pderiv 1 P),entry_sub,entry_flow,entry_flow]

structure Rows (k : ℕ) (a b c d e : ℕ → K) : Prop where
  au : ∀ {j}, k+1 < j → a j = 0
  bu : ∀ {j}, 2*k+1 < j → b j = 0
  cu : ∀ {j}, k+1 < j → c j = 0
  du : ∀ {j}, 2*k+1 < j → d j = 0
  eu : ∀ {j}, 3*k+1 < j → e j = 0
  bn : b (2*k+1) ≠ 0
  c0 : c 0 = a 0
  c1 : c 1 = 0
  third : ∀ j : ℕ, 0 < j → (2*(j:K)-2)*c j = (3*(j:K)-1)*a j
  second : ∀ j : ℕ, 0 < j → (2*(j:K)-1)*d j =
    3*j*b j + 2*mix c a j - mix a c j
  first : ∀ j : ℕ, 0 < j → 2*j*e j = 2*mix c b j + mix d a j - mix a d j
  zero : ∀ j : ℕ, 0 < j → mix d b j = mix a e j
  nonzero : d 0*b 1 - a 0*e 1 ≠ 0

theorem System.rows (h : System k P Q W μ) (hk : 0 < k) :
    Rows k (entry Q 1) (entry Q 0) (entry P 2) (entry P 1) (entry P 0) := by
  have hp : entry P 3 = linear := by
    funext j
    by_cases h₀ : j = 1
    · simp [h₀,h.p31,linear]
    · rw [h.left_zero (by omega)]
      simp [linear,h₀]
  have hq : entry Q 2 = linear := by
    funext j
    by_cases h₀ : j = 1
    · simp [h₀,h.q21,linear]
    · rw [h.right_zero (by omega)]
      simp [linear,h₀]
  have hp' : entry P 4 = 0 := by funext j; exact h.left_zero (by omega)
  have hq' : entry Q 3 = 0 := by funext j; exact h.right_zero (by omega)
  have hq'' : entry Q 4 = 0 := by funext j; exact h.right_zero (by omega)
  have hv (i j : ℕ) (hi : i < 4) (hj : 0 < j) : flow P Q i j-flow Q P i j = 0 := by
    rw [← jac_flow,h.equation,entry_add,entry_xy_one,ite_eq_right (by omega),zero_add]
    exact Triple.offset_zero h.offset (Or.inl hj)
  refine ⟨fun hj => h.right_zero (by omega),fun hj => h.right_zero (by omega),
    fun hj => h.left_zero (by omega),fun hj => h.left_zero (by omega),
    fun hj => h.left_zero (by omega),h.corner,h.p20.trans h.q10.symm,h.p21,?_,?_,?_,?_,?_⟩
  · intro j hj
    have ht := hv 3 j (by decide) hj
    norm_num [flow,Finset.sum_range_succ,hp,hq,hp',hq',hq''] at ht
    linear_combination -ht
  · intro j hj
    have ht := hv 2 j (by decide) hj
    norm_num [flow,Finset.sum_range_succ,hp,hq,hq'] at ht
    linear_combination -ht
  · intro j hj
    have ht := hv 1 j (by decide) hj
    norm_num [flow,Finset.sum_range_succ,hq] at ht
    linear_combination -ht
  · intro j hj
    have ht := hv 0 j (by decide) hj
    simpa [flow,sub_eq_zero] using ht
  · have ht := congrArg (fun F => entry F 0 0) h.equation
    norm_num [jac_flow,flow,mix,entry_add,entry_xy_one] at ht
    rw [ht]
    exact h.constant

theorem rows [CharZero K] [IsAlgClosed K] {H : Plane K} {z : K} {r s : ℕ}
    (u : Family k r s) (h : Branch P Q H z 16 r s 12 4 4 1 4 3 3) :
    ∃ a b c d e : ℕ → K, Rows k a b c d e := by
  obtain ⟨_,_,_,_,_,hh⟩ := small u h
  obtain ⟨_,_,he⟩ := hh.normalize
  exact ⟨_,_,_,_,_,he.rows u.pos⟩

end J2.Direct
