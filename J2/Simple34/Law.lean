module

public import J2.GD.Simple34

/-! # Squared residues of the ratio at terminal cubics -/

@[expose] public section
noncomputable section
namespace J2.Simple34
open Polynomial GD

variable {K : Type*} [Field K] [CharZero K] {A B R : K[X]} {u L v : K}

theorem thirds (h : EndForm 3 4 1 3 A B u L) (hn : L ≠ 0)
    (hd : R.degree < 6) (hr : R.coeff 5 = v*(A^2).coeff 6) (ht : A^2 ∣ B^2-R) :
    9*v^2*u^3 = L := by
  obtain ⟨f,g,t⟩ := h.compress hn (by decide) (by decide) (by decide) (q := 2) rfl
  have hf : f.natDegree ≤ 1 := by have := t.small.low; omega
  have hg : g.natDegree ≤ 1 := by have := t.large.low; omega
  have h₁ := t.jet.first_coeff (by decide)
  have hh := t.high hf hg rfl rfl
  norm_num at h₁ hh
  rw [eq_div_iff (by simp [t.unit])] at hh
  obtain ⟨l,hl⟩ := jet_exists 2 2 (by decide : 0 < 3) t.jet.base
  have hl₁ := hl.first_coeff (by decide)
  norm_num at hl₁
  have hv := t.coefficient (j := 2) (p := 2) (w := 0) (d := 1) (v := v)
    (by decide) (by decide) (by decide) rfl rfl hd hr (by simpa using ht) hl
  have hw : v = u^2*l.coeff 1 := by
    apply mul_left_cancel₀ (pow_ne_zero 6 t.unit)
    linear_combination -hv
  rw [hw]
  linear_combination hh-u^7*f.coeff 1*h₁+
    (3*l.coeff 1+2*f.coeff 1)*u^7*hl₁

theorem integral (h : EndForm 3 4 1 1 A B u L) (hn : L ≠ 0)
    (hd : R.degree < 6) (hr : R.coeff 5 = v*(A^2).coeff 6) (ht : A^2 ∣ B^2-R) :
    v = 0 ∨ 9*v^2*u^3 = L := by
  obtain ⟨f,g,t⟩ := h.compress hn (by decide) (by decide) (by decide) (q := 6) rfl
  have hf : f.natDegree ≤ 3 := by have := t.small.low; omega
  have hg : g.natDegree ≤ 4 := by have := t.large.low; omega
  let a := f.coeff 1
  let p := f.coeff 2-a^2/3
  let b := f.coeff 3-a*p/3-a^3/27
  have hp : f.coeff 2 = p+a^2/3 := by unfold p; ring
  have hb : f.coeff 3 = b+a*p/3+a^3/27 := by unfold b; ring
  obtain ⟨l,hl⟩ := jet_exists 2 4 (by decide : 0 < 3) t.jet.base
  have hv := t.coefficient (j := 2) (p := 2) (w := 0) (d := 3) (v := v)
    (by decide) (by decide) (by decide) rfl rfl hd hr (by simpa using ht) hl
  have h₀ : l.coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero,hl.value]
  have h₁ := hl.first_coeff (by decide)
  have h₂ := hl.recurrence 2 (by decide)
  have h₃ := hl.recurrence 3 (by decide)
  norm_num [Finset.sum_range_succ,h₀,hp,hb,show f.coeff 1 = a from rfl] at h₁ h₂ h₃
  have hw : v = 2*b*u^2/3 := by
    have hl₁ : l.coeff 1 = 2*a/3 := by linear_combination h₁/3
    rw [hl₁] at h₂ h₃
    have hl₂ : l.coeff 2 = 2*p/3+a^2/9 := by linear_combination h₂/6
    rw [hl₂] at h₃
    apply mul_left_cancel₀ (pow_ne_zero 6 t.unit)
    linear_combination -hv+u^8*h₃/9
  have ht' := t.small.bracket t.large (pow_ne_zero _ t.unit) (pow_ne_zero _ t.unit) t.bp
    h.da.le h.db.le (by decide : 4*(3*1) = 3*(4*1)) (rfl : 1*6+1 = 3*1+4*1) h.eqn
  have h₆ := theta_recurrence 4 3 g t.jet.base 6
  rw [ht',coeff_C_mul,coeff_X_pow_self,mul_one] at h₆
  have h₁ := t.jet.first_coeff (by decide)
  have h₂ := t.jet.recurrence 2 (by decide)
  have h₃ := t.jet.recurrence 3 (by decide)
  have h₄ := t.jet.recurrence 4 (by decide)
  have h₅ := t.jet.recurrence 5 (by decide)
  have hF (i : ℕ) (hi : 3 < i) : f.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (hf.trans_lt hi)
  have hG (i : ℕ) (hi : 4 < i) : g.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (hg.trans_lt hi)
  norm_num [Finset.sum_range_succ,t.large.base,hp,hb,show f.coeff 1 = a from rfl,hF,hG]
    at h₁ h₂ h₃ h₄ h₅ h₆
  have g₁ : g.coeff 1 = 4*a/3 := by linear_combination h₁/3
  rw [g₁] at h₂ h₃ h₄
  have g₂ : g.coeff 2 = 2*a^2/3+4*p/3 := by linear_combination h₂/6
  rw [g₂] at h₃ h₄ h₅
  have g₃ : g.coeff 3 = 4*a^3/27+8*a*p/9+4*b/3 := by linear_combination h₃/9
  rw [g₃] at h₄ h₅ h₆
  have g₄ : g.coeff 4 = a^4/81+4*a^2*p/27+4*a*b/9+2*p^2/9 := by
    linear_combination h₄/12
  rw [g₄] at h₅ h₆
  have hh : p*b = 0 := by linear_combination -3*h₅/20
  rcases mul_eq_zero.mp hh with he|he
  · right
    rw [div_eq_iff (by simp [t.unit])] at h₆
    rw [he] at h₆
    rw [hw]
    linear_combination -h₆
  left
  rw [hw,he]
  ring

end J2.Simple34
