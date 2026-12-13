module

public import J2.Coefficients.Window
public import J2.Local.Perturbed

/-! # The four layers just above the (7,3) terminal face -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyFour.Seventh
open MvPolynomial Window

variable {K : Type*} [Field K] [CharZero K] {P Q U V : Plane K}

def UnitSource (P Q : Plane K) := ∃ W : Plane K,
  localJac 12 16 P Q = x K^14*W ∧ (border W).coeff 0 ≠ 0

omit [CharZero K] in
theorem UnitSource.shifts (h : UnitSource P Q) (path : Shifts 3 4 7 1 P Q U V) :
    UnitSource U V := by
  induction path with
  | refl => exact h
  | @push _ _ _ a z _ t _ _ _ ih =>
    obtain ⟨W,he,hn⟩ := ih
    refine ⟨subst (x K) (shiftY a z) W,?_,by rw [border_shear _ t.ap]; exact hn⟩
    rw [localJac_subst_y,he,map_mul,map_pow,subst_x,
      show pderiv 1 (shiftY a z) = 1 by simp [shiftY,x,y],mul_one]

set_option maxHeartbeats 1200000 in
theorem short_rows (hp : Bound (inward (↑(7:ℕ)) (↑(3:ℕ))) P (-(↑(21:ℕ):ℤ)))
    (hq : Bound (inward (↑(7:ℕ)) (↑(3:ℕ))) Q (-(↑(28:ℕ):ℤ)))
    (hj : UnitSource P Q) (hp₀ : entry P 0 3 ≠ 0) :
    entry P 5 1 = 0 ∧ (entry P 3 2)^2 = 3*entry P 0 3*entry P 6 1 := by
  obtain ⟨W,hw,hn⟩ := hj
  have early (i j : ℕ) (hi : i < 14) : entry (y K*localJac 12 16 P Q) i j = 0 := by
    rw [hw,mul_left_comm,entry_x_pow_mul hi]
  have h₀ : entry (y K*localJac 12 16 P Q) 14 1 ≠ 0 := by
    rw [hw,mul_left_comm,entry_row,map_mul,border_y]
    simpa using hn
  rw [jacobian hp hq,show pairs 7 3 21 28 14 1 = [(7,0)] by decide +kernel] at h₀
  norm_num at h₀
  have h1 : -15*entry P 0 3*entry Q 7 1 +20*entry P 7 0*entry Q 0 4 = 0 := by
    have he := early 7 4 (by decide)
    rw [jacobian hp hq,show pairs 7 3 21 28 7 4 = [(0,3),(7,0)] by decide +kernel] at he
    norm_num at he
    linear_combination he
  have h2 : -2*entry P 5 1*entry Q 7 1 +10*entry P 7 0*entry Q 5 2 = 0 := by
    have he := early 12 2 (by decide)
    rw [jacobian hp hq,show pairs 7 3 21 28 12 2 = [(5,1),(7,0)] by decide +kernel] at he
    norm_num at he
    linear_combination he
  have h3 : -9*entry P 0 3*entry Q 5 2 +12*entry P 5 1*entry Q 0 4 = 0 := by
    have he := early 5 5 (by decide)
    rw [jacobian hp hq,show pairs 7 3 21 28 5 5 = [(0,3),(5,1)] by decide +kernel] at he
    norm_num at he
    linear_combination he
  have h4 : -18*entry P 0 3*entry Q 10 0 -9*entry P 3 2*entry Q 7 1 +3*entry P 5 1*entry Q 5 2 +15*entry P 7 0*entry Q 3 3 = 0 := by
    have he := early 10 3 (by decide)
    rw [jacobian hp hq,show pairs 7 3 21 28 10 3 = [(0,3),(3,2),(5,1),(7,0)] by decide +kernel] at he
    norm_num at he
    linear_combination he
  have h5 : -3*entry P 0 3*entry Q 3 3 +4*entry P 3 2*entry Q 0 4 = 0 := by
    have he := early 3 6 (by decide)
    rw [jacobian hp hq,show pairs 7 3 21 28 3 6 = [(0,3),(3,2)] by decide +kernel] at he
    norm_num at he
    linear_combination he
  have h6 : -12*entry P 3 2*entry Q 10 0 -entry P 5 1*entry Q 8 1 -3*entry P 6 1*entry Q 7 1 +10*entry P 7 0*entry Q 6 2 +8*entry P 8 0*entry Q 5 2 = 0 := by
    have he := early 13 2 (by decide)
    rw [jacobian hp hq,show pairs 7 3 21 28 13 2 = [(3,2),(5,1),(6,1),(7,0),(8,0)] by decide +kernel] at he
    norm_num at he
    linear_combination he
  have h7 : -6*entry P 0 3*entry Q 6 2 -11*entry P 1 3*entry Q 5 2 +entry P 3 2*entry Q 3 3 +13*entry P 5 1*entry Q 1 4 +8*entry P 6 1*entry Q 0 4 = 0 := by
    have he := early 6 5 (by decide)
    rw [jacobian hp hq,show pairs 7 3 21 28 6 5 = [(0,3),(1,3),(3,2),(5,1),(6,1)] by decide +kernel] at he
    norm_num at he
    linear_combination he
  have b : entry Q 7 1 ≠ 0 := h₀.2
  have e₁ : 4*entry P 7 0*entry Q 0 4 = 3*entry P 0 3*entry Q 7 1 := by
    linear_combination h1 / 5
  have e₂ : entry P 5 1 = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero hp₀ b)
    linear_combination entry P 0 3 / 8 * h2 + 5 * entry P 7 0 / 36 * h3 -
      5 * entry P 5 1 / 12 * e₁
  have e₃ : entry Q 5 2 = 0 := by
    apply mul_left_cancel₀ hp₀
    rw [e₂] at h3
    linear_combination -h3 / 9
  have e₄ : entry P 7 0 * entry Q 3 3 = entry P 3 2 * entry Q 7 1 := by
    apply mul_left_cancel₀ hp₀
    linear_combination entry P 3 2 / 3 * e₁ - entry P 7 0 / 3 * h5
  rw [e₂] at h4 h6 h7
  rw [e₃] at h6 h7
  have e₅ : 3*entry P 0 3*entry Q 10 0 = entry P 3 2*entry Q 7 1 := by
    linear_combination -h4 / 6 + 5/2 * e₄
  refine ⟨e₂,mul_left_cancel₀ b ?_⟩
  linear_combination -3*entry P 0 3 / 7 * h6 - 5*entry P 7 0 / 7 * h7 -
    12*entry P 3 2 / 7 * e₅ + 5*entry P 3 2 / 7 * e₄ + 10 * entry P 6 1 / 7 * e₁

omit [CharZero K] in
theorem cube_rows {S : Plane K} (h : Bound (inward 7 3) S (-7)) :
    entry (S^3) 5 1 = 0 ∧ (entry (S^3) 3 2)^2 = 3*entry (S^3) 0 3*entry (S^3) 6 1 := by
  have h₁ : Bound (inward (↑(3:ℕ)) (↑(1:ℕ))) S (-(↑(3:ℕ):ℤ)) := by
    intro m hm
    have hh := h m hm
    rw [wt_inward] at hh ⊢
    omega
  have h₂ : Bound (inward (↑(3:ℕ)) (↑(1:ℕ))) (S^2) (-(↑(6:ℕ):ℤ)) := h₁.pow 2
  rw [pow_succ,product h₂ h₁,product h₂ h₁,product h₂ h₁,product h₂ h₁,
    show pairs 3 1 6 3 5 1 = [] by decide +kernel,
    show pairs 3 1 6 3 3 2 = [(0,2),(3,1)] by decide +kernel,
    show pairs 3 1 6 3 0 3 = [(0,2)] by decide +kernel,
    show pairs 3 1 6 3 6 1 = [(3,1),(6,0)] by decide +kernel]
  norm_num [sq,product h₁ h₁]
  rw [show pairs 3 1 3 3 0 2 = [(0,1)] by decide +kernel,
    show pairs 3 1 3 3 3 1 = [(0,1),(3,0)] by decide +kernel,
    show pairs 3 1 3 3 6 0 = [(3,0)] by decide +kernel]
  norm_num
  ring

variable [IsAlgClosed K] {k : ℕ} {f : Polynomial K}

theorem contact (hp : Starts P 3) (hq : Starts Q 4) (hj : UnitSource P Q)
    (he : PowerRow 3 P k f) (hk : k < 7) :
    2 ≤ f.natTrailingDegree := by
  have h : Perturbed P Q 3 4 4 14 :=
    ⟨by decide,by decide,by decide,hp,hq,by obtain ⟨W,hw,_⟩ := hj; exact ⟨W,hw⟩⟩
  obtain ⟨U,V,path,g,h₁,h₂⟩ := h.reach (by decide : 0 < 7) (by decide : 0 < 3) (by decide) (by decide)
  have ht := he.shifts path
  have hu : Starts U (3*1) := g.first
  rcases ht.initial_order (by decide) (by decide) hu h₁ (by decide) with hl|hl
  · exact hl
  by_contra! hn
  have h₃ : entry U 0 3 ≠ 0 := mem_support_iff.mp g.first.mem
  obtain ⟨h₅,h₆⟩ := short_rows h₁ h₂ (hj.shifts path) h₃
  obtain ⟨S,T,hT,hf⟩ := ht.repr
  have hs := (starts_pow hu hT ht.pos (by decide)).power_bound hu (by decide)
    (by decide) h₁ ⟨T,hT⟩ (by omega) ht.pos
  obtain ⟨h₅',h₆'⟩ := cube_rows hs
  have hh : entry U k 1 ≠ entry (S^3) k 1 := by
    rw [Ne,← sub_eq_zero,← entry_sub,hT,entry_row,hf]
    rw [← show f.natTrailingDegree = 1 by omega]
    exact Polynomial.coeff_natTrailingDegree_ne_zero.mpr ht.nz
  rcases (show k = 5 ∨ k = 6 by omega) with rfl|rfl
  · exact hh (h₅.trans h₅'.symm)
  have hd : x K^6 ∣ U-S^3 := ⟨_,hT⟩
  have hp' := x_dvd_entry hd (by decide : 3 < 6) 2
  have hq' := x_dvd_entry hd (by decide : 0 < 6) 3
  rw [entry_sub,sub_eq_zero] at hp' hq'
  rw [← hp',← hq'] at h₆'
  exact hh (mul_left_cancel₀ (mul_ne_zero (by norm_num) h₃) (h₆.symm.trans h₆'))

end J2.TwoTwentyFour.Seventh
