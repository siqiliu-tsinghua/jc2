module

public import J2.Coefficients.Window
public import J2.Local.Perturbed

/-! # The fourth correction at the nonzero simple roots -/

@[expose] public section
noncomputable section
namespace J2.DoubleNine
open MvPolynomial Window

variable {K : Type*} [Field K] [CharZero K] {P Q U V : Plane K}

def UnitSource (P Q : Plane K) := ∃ W : Plane K,
  localJac 9 12 P Q = x K^10*W ∧ (border W).coeff 0 ≠ 0

omit [CharZero K] in
theorem UnitSource.shifts (h : UnitSource P Q) (path : Shifts 3 4 5 1 P Q U V) :
    UnitSource U V := by
  induction path with
  | refl => exact h
  | @push _ _ _ a z _ t _ _ _ ih =>
    obtain ⟨W,he,hn⟩ := ih
    refine ⟨subst (x K) (shiftY a z) W,?_,by rw [border_shear _ t.ap]; exact hn⟩
    rw [localJac_subst_y,he,map_mul,map_pow,subst_x,
      show pderiv 1 (shiftY a z) = 1 by simp [shiftY,x,y],mul_one]

set_option maxHeartbeats 1200000 in
theorem short_rows (hp : Bound (inward (↑(5:ℕ)) (↑(3:ℕ))) P (-(↑(15:ℕ):ℤ)))
    (hq : Bound (inward (↑(5:ℕ)) (↑(3:ℕ))) Q (-(↑(20:ℕ):ℤ)))
    (hj : UnitSource P Q) (hp₀ : entry P 0 3 ≠ 0) :
    (entry P 2 2)^2 = 3*entry P 0 3*entry P 4 1 := by
  obtain ⟨W,hw,hn⟩ := hj
  have early (i j : ℕ) (hi : i < 10) : entry (y K*localJac 9 12 P Q) i j = 0 := by
    rw [hw,mul_left_comm,entry_x_pow_mul hi]
  have h₀ : entry (y K*localJac 9 12 P Q) 10 1 ≠ 0 := by
    rw [hw,mul_left_comm,entry_row,map_mul,border_y]
    simpa using hn
  rw [jacobian hp hq,show pairs 5 3 15 20 10 1 = [(5,0)] by decide +kernel] at h₀
  norm_num at h₀
  have h1 : -12*entry P 0 3*entry Q 5 1 + 16*entry P 5 0*entry Q 0 4 = 0 := by
    have he := early 5 4 (by decide)
    rw [jacobian hp hq,show pairs 5 3 15 20 5 4 = [(0,3),(5,0)] by decide +kernel] at he
    norm_num at he
    linear_combination he
  have h2 : -3*entry P 0 3*entry Q 2 3 + 4*entry P 2 2*entry Q 0 4 = 0 := by
    have he := early 2 6 (by decide)
    rw [jacobian hp hq,show pairs 5 3 15 20 2 6 = [(0,3),(2,2)] by decide +kernel] at he
    norm_num at he
    linear_combination he
  have h3 : -15*entry P 0 3*entry Q 7 0 - 7*entry P 2 2*entry Q 5 1 + 12*entry P 5 0*entry Q 2 3 = 0 := by
    have he := early 7 3 (by decide)
    rw [jacobian hp hq,show pairs 5 3 15 20 7 3 = [(0,3),(2,2),(5,0)] by decide +kernel] at he
    norm_num at he
    linear_combination he
  have h4 : -6*entry P 0 3*entry Q 4 2 + entry P 2 2*entry Q 2 3 + 8*entry P 4 1*entry Q 0 4 = 0 := by
    have he := early 4 5 (by decide)
    rw [jacobian hp hq,show pairs 5 3 15 20 4 5 = [(0,3),(2,2),(4,1)] by decide +kernel] at he
    norm_num at he
    linear_combination he
  have h5 : -10*entry P 2 2*entry Q 7 0 - 2*entry P 4 1*entry Q 5 1 + 8*entry P 5 0*entry Q 4 2 = 0 := by
    have he := early 9 2 (by decide)
    rw [jacobian hp hq,show pairs 5 3 15 20 9 2 = [(2,2),(4,1),(5,0)] by decide +kernel] at he
    norm_num at he
    linear_combination he
  have b : entry Q 5 1 ≠ 0 := h₀.2
  have e₁ : 4*entry P 5 0*entry Q 0 4 = 3*entry P 0 3*entry Q 5 1 := by
    linear_combination h1 / 4
  have e₂ : entry P 5 0 * entry Q 2 3 = entry P 2 2 * entry Q 5 1 := by
    apply mul_left_cancel₀ hp₀
    linear_combination entry P 2 2 / 3 * e₁ - entry P 5 0 / 3 * h2
  have e₃ : 3*entry P 0 3*entry Q 7 0 = entry P 2 2*entry Q 5 1 := by
    linear_combination -h3 / 5 + 12/5 * e₂
  apply mul_left_cancel₀ b
  linear_combination -entry P 0 3 / 2 * h5 - 2*entry P 5 0 / 3 * h4 -
    5*entry P 2 2 / 3 * e₃ + 2*entry P 2 2 / 3 * e₂ + 4 * entry P 4 1 / 3 * e₁

omit [CharZero K] in
theorem cube_rows {S : Plane K} (h : Bound (inward 5 3) S (-5)) :
    (entry (S^3) 2 2)^2 = 3*entry (S^3) 0 3*entry (S^3) 4 1 := by
  have h₁ : Bound (inward (↑(2:ℕ)) (↑(1:ℕ))) S (-(↑(2:ℕ):ℤ)) := by
    intro m hm
    have hh := h m hm
    rw [wt_inward] at hh ⊢
    omega
  have h₂ : Bound (inward (↑(2:ℕ)) (↑(1:ℕ))) (S^2) (-(↑(4:ℕ):ℤ)) := h₁.pow 2
  rw [pow_succ S 2,product h₂ h₁,product h₂ h₁,product h₂ h₁,
    show pairs 2 1 4 2 2 2 = [(0,2),(2,1)] by decide +kernel,
    show pairs 2 1 4 2 0 3 = [(0,2)] by decide +kernel,
    show pairs 2 1 4 2 4 1 = [(2,1),(4,0)] by decide +kernel]
  norm_num [sq,product h₁ h₁]
  rw [show pairs 2 1 2 2 0 2 = [(0,1)] by decide +kernel,
    show pairs 2 1 2 2 2 1 = [(0,1),(2,0)] by decide +kernel,
    show pairs 2 1 2 2 4 0 = [(2,0)] by decide +kernel]
  norm_num
  ring

variable [IsAlgClosed K] {k : ℕ} {f : Polynomial K}

theorem contact (hp : Starts P 3) (hq : Starts Q 4) (hj : UnitSource P Q)
    (he : PowerRow 3 P k f) (hk : k < 5) :
    2 ≤ f.natTrailingDegree := by
  have h : Perturbed P Q 3 4 3 10 :=
    ⟨by decide,by decide,by decide,hp,hq,by obtain ⟨W,hw,_⟩ := hj; exact ⟨W,hw⟩⟩
  obtain ⟨U,V,path,g,h₁,h₂⟩ := h.reach (by decide : 0 < 5) (by decide : 0 < 3) (by decide) (by decide)
  have ht := he.shifts path
  have hu : Starts U (3*1) := g.first
  rcases ht.initial_order (by decide) (by decide) hu h₁ (by decide) with hl|hl
  · exact hl
  by_contra! hn
  have h₃ : entry U 0 3 ≠ 0 := mem_support_iff.mp g.first.mem
  have h₆ := short_rows h₁ h₂ (hj.shifts path) h₃
  obtain ⟨S,T,hT,hf⟩ := ht.repr
  have hs := (starts_pow hu hT ht.pos (by decide)).power_bound hu (by decide)
    (by decide) h₁ ⟨T,hT⟩ (by omega) ht.pos
  have h₆' := cube_rows hs
  have hh : entry U k 1 ≠ entry (S^3) k 1 := by
    rw [Ne,← sub_eq_zero,← entry_sub,hT,entry_row,hf]
    rw [← show f.natTrailingDegree = 1 by omega]
    exact Polynomial.coeff_natTrailingDegree_ne_zero.mpr ht.nz
  obtain rfl : k = 4 := by omega
  have hd : x K^4 ∣ U-S^3 := ⟨_,hT⟩
  have hp' := x_dvd_entry hd (by decide : 2 < 4) 2
  have hq' := x_dvd_entry hd (by decide : 0 < 4) 3
  rw [entry_sub,sub_eq_zero] at hp' hq'
  rw [← hp',← hq'] at h₆'
  exact hh (mul_left_cancel₀ (mul_ne_zero (by norm_num) h₃) (h₆.symm.trans h₆'))

end J2.DoubleNine
