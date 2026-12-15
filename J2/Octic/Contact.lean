module

public import J2.Coefficients.Window
public import J2.Local.Perturbed

/-! # The first layers of the (11,4) terminal face -/

@[expose] public section
noncomputable section
namespace J2.Octic
open MvPolynomial Window

variable {K : Type*} [Field K] [CharZero K] {P Q U V : Plane K}

def UnitSource (P Q : Plane K) := ∃ W : Plane K,
  localJac 16 20 P Q = x K^22*W ∧ (border W).coeff 0 ≠ 0

omit [CharZero K] in
theorem UnitSource.shifts (h : UnitSource P Q) (path : Shifts 4 5 11 1 P Q U V) :
    UnitSource U V := by
  induction path with
  | refl => exact h
  | @push _ _ _ a z _ t _ _ _ ih =>
    obtain ⟨W,he,hn⟩ := ih
    refine ⟨subst (x K) (shiftY a z) W,?_,by rw [border_shear _ t.ap]; exact hn⟩
    rw [localJac_subst_y,he,map_mul,map_pow,subst_x,
      show pderiv 1 (shiftY a z) = 1 by simp [shiftY,x,y],mul_one]

set_option maxHeartbeats 1200000 in
theorem short_rows (hp : Bound (inward (↑(11:ℕ)) (↑(4:ℕ))) P (-(↑(44:ℕ):ℤ)))
    (hq : Bound (inward (↑(11:ℕ)) (↑(4:ℕ))) Q (-(↑(55:ℕ):ℤ)))
    (hj : UnitSource P Q) (hp₀ : entry P 0 4 ≠ 0) :
    8*entry P 0 4*entry P 6 2 = 3*(entry P 3 3)^2 := by
  obtain ⟨W,hw,hn⟩ := hj
  have early (i j : ℕ) (hi : i < 22) : entry (y K*localJac 16 20 P Q) i j = 0 := by
    rw [hw,mul_left_comm,entry_x_pow_mul hi]
  have h₀ : entry (y K*localJac 16 20 P Q) 22 1 ≠ 0 := by
    rw [hw,mul_left_comm,entry_row,map_mul,border_y]
    simpa using hn
  rw [jacobian hp hq,show pairs 11 4 44 55 22 1 = [(11,0)] by decide +kernel] at h₀
  norm_num at h₀
  have h1 : -20*entry P 0 4*entry Q 11 1 +25*entry P 11 0*entry Q 0 5 = 0 := by
    have he := early 11 5 (by decide)
    rw [jacobian hp hq,show pairs 11 4 44 55 11 5 = [(0,4),(11,0)] by decide +kernel] at he
    norm_num at he
    linear_combination he
  have h2 : -4*entry P 0 4*entry Q 3 4 +5*entry P 3 3*entry Q 0 5 = 0 := by
    have he := early 3 8 (by decide)
    rw [jacobian hp hq,show pairs 11 4 44 55 3 8 = [(0,4),(3,3)] by decide +kernel] at he
    norm_num at he
    linear_combination he
  have h3 : -24*entry P 0 4*entry Q 14 0 -14*entry P 3 3*entry Q 11 1 +20*entry P 11 0*entry Q 3 4 = 0 := by
    have he := early 14 4 (by decide)
    rw [jacobian hp hq,show pairs 11 4 44 55 14 4 = [(0,4),(3,3),(11,0)] by decide +kernel] at he
    norm_num at he
    linear_combination he
  have h4 : -8*entry P 0 4*entry Q 6 3 +entry P 3 3*entry Q 3 4 +10*entry P 6 2*entry Q 0 5 = 0 := by
    have he := early 6 7 (by decide)
    rw [jacobian hp hq,show pairs 11 4 44 55 6 7 = [(0,4),(3,3),(6,2)] by decide +kernel] at he
    norm_num at he
    linear_combination he
  have h5 : -18*entry P 3 3*entry Q 14 0 -8*entry P 6 2*entry Q 11 1 +15*entry P 11 0*entry Q 6 3 = 0 := by
    have he := early 17 3 (by decide)
    rw [jacobian hp hq,show pairs 11 4 44 55 17 3 = [(3,3),(6,2),(11,0)] by decide +kernel] at he
    norm_num at he
    linear_combination he
  have b : entry Q 11 1 ≠ 0 := h₀.2
  have e₁ : 5*entry P 11 0*entry Q 0 5 = 4*entry P 0 4*entry Q 11 1 := by
    linear_combination h1 / 5
  have e₂ : entry P 11 0 * entry Q 3 4 = entry P 3 3 * entry Q 11 1 := by
    apply mul_left_cancel₀ hp₀
    linear_combination entry P 3 3 / 4 * e₁ - entry P 11 0 / 4 * h2
  have e₃ : 4*entry P 0 4*entry Q 14 0 = entry P 3 3*entry Q 11 1 := by
    linear_combination -h3 / 6 + 10/3 * e₂
  apply mul_left_cancel₀ b
  linear_combination 8 * entry P 0 4 / 7 * h5 + 15 * entry P 11 0 / 7 * h4 +
    36 * entry P 3 3 / 7 * e₃ - 15 * entry P 3 3 / 7 * e₂ - 30 * entry P 6 2 / 7 * e₁

omit [CharZero K] in
theorem fourth_rows {S : Plane K} (h : Bound (inward 11 4) S (-11)) :
    8*entry (S^4) 0 4*entry (S^4) 6 2 = 3*(entry (S^4) 3 3)^2 := by
  have h₁ : Bound (inward (↑(3:ℕ)) (↑(1:ℕ))) S (-(↑(3:ℕ):ℤ)) := by
    intro m hm
    have hh := h m hm
    rw [wt_inward] at hh ⊢
    omega
  have h₂ : Bound (inward (↑(3:ℕ)) (↑(1:ℕ))) (S^2) (-(↑(6:ℕ):ℤ)) := h₁.pow 2
  rw [show S^4 = S^2*S^2 by ring,product h₂ h₂,product h₂ h₂,product h₂ h₂,
    show pairs 3 1 6 6 0 4 = [(0,2)] by decide +kernel,
    show pairs 3 1 6 6 6 2 = [(0,2),(3,1),(6,0)] by decide +kernel,
    show pairs 3 1 6 6 3 3 = [(0,2),(3,1)] by decide +kernel]
  norm_num [sq,product h₁ h₁]
  rw [show pairs 3 1 3 3 0 2 = [(0,1)] by decide +kernel,
    show pairs 3 1 3 3 3 1 = [(0,1),(3,0)] by decide +kernel,
    show pairs 3 1 3 3 6 0 = [(3,0)] by decide +kernel]
  norm_num
  ring

variable [IsAlgClosed K] {k : ℕ} {f : Polynomial K}

theorem contact (hp : Starts P 4) (hq : Starts Q 5) (hj : UnitSource P Q)
    (he : PowerRow 4 P k f) (hk : k < 7) :
    3 ≤ f.natTrailingDegree := by
  have h : Perturbed P Q 4 5 4 22 :=
    ⟨by decide,by decide,by decide,hp,hq,by obtain ⟨W,hw,_⟩ := hj; exact ⟨W,hw⟩⟩
  obtain ⟨U,V,path,g,h₁,h₂⟩ := h.reach (by decide : 0 < 11) (by decide : 0 < 4) (by decide) (by decide)
  have ht := he.shifts path
  have hu : Starts U (4*1) := g.first
  rcases ht.initial_order (by decide) (by decide) hu h₁ (by decide) with hl|hl
  · exact hl
  by_contra! hn
  have h₃ : entry U 0 4 ≠ 0 := mem_support_iff.mp g.first.mem
  have h₆ := short_rows h₁ h₂ (hj.shifts path) h₃
  obtain ⟨S,T,hT,hf⟩ := ht.repr
  have hs := (starts_pow hu hT ht.pos (by decide)).power_bound hu (by decide)
    (by decide) h₁ ⟨T,hT⟩ (by omega) ht.pos
  have h₆' := fourth_rows hs
  have hh : entry U k 2 ≠ entry (S^4) k 2 := by
    rw [Ne,← sub_eq_zero,← entry_sub,hT,entry_row,hf]
    rw [← show f.natTrailingDegree = 2 by omega]
    exact Polynomial.coeff_natTrailingDegree_ne_zero.mpr ht.nz
  obtain rfl : k = 6 := by omega
  have hd : x K^6 ∣ U-S^4 := ⟨_,hT⟩
  have hp' := x_dvd_entry hd (by decide : 3 < 6) 3
  have hq' := x_dvd_entry hd (by decide : 0 < 6) 4
  rw [entry_sub,sub_eq_zero] at hp' hq'
  rw [← hp',← hq'] at h₆'
  exact hh (mul_left_cancel₀ (mul_ne_zero (by norm_num) h₃) (h₆.trans h₆'.symm))

end J2.Octic
