module

public import J2.GD.Five23.Identity
public import J2.GD.Swapped
public import J2.GD.TerminalValue

/-! # The quadratic law of a fivefold residue and its incompatibility at opposite amplitudes -/

@[expose] public section
noncomputable section
namespace J2.GD.Five23
open Check Polynomial

variable {K : Type*} [Field K] [CharZero K] {f g l A B R : Polynomial K}
    {u v w J : K}

def Law (x y : K) := 13*x^2+2*x*y+y^2 = 0

theorem jet_law (h : Jet 3 2 12 f g) (s : Jet 1 2 4 f l)
    (hf : f.natDegree ≤ 5) (hg : g.natDegree ≤ 7) :
    Law (l.coeff 3^4) (f.coeff 5*g.coeff 7) := by
  let σ := fun x => f.coeff (decode x)
  have hs (i : ℕ) : Check.eval σ (scaledBase 4 5 i) = (↑(4:ℕ):K)^i*f.coeff i :=
    scaled_base hf (by decide) _ _
  have ht := scaled_eval h (by decide) hs rfl large_checked
  have hl := scaled_eval s (by decide) hs rfl root_checked
  have hz : Zeroes σ constraints := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    rw [List.mem_range'] at hi
    rw [ht _ (by omega),coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < i),mul_zero]
  have he : Check.eval σ target = 0 := hz.block weight24
  simp only [target,quadratic,square,Check.eval_add,Check.eval_mul,eval_times,value_one,mul_one,
    hl 3 (by decide),hs 5,ht 7 (by decide)] at he
  norm_num at he
  unfold Law
  linear_combination he/281474976710656

theorem law (h : EndForm 2 3 5 2 A B u (2*J)) (hj : J ≠ 0)
    (hd : R.degree < 10) (hr : R.coeff 9 = v*A.coeff 10) (ht : A ∣ B-R) :
    Law (v^4*u) J := by
  obtain ⟨f,g,t⟩ := h.compress (by simp [hj]) (by decide) (by decide) (by decide)
    (q := 12) rfl
  have hf : f.natDegree ≤ 5 := by have := t.small.low; omega
  have hg : g.natDegree ≤ 7 := by have := t.large.low; omega
  obtain ⟨l,hl⟩ := jet_exists (f := f) 1 4 (by decide : 0 < 2) t.jet.base
  have hv := t.coefficient (v := v) (p := 1) (j := 1) (w := 0) (d := 3)
    (by decide) (by decide) (by decide) rfl rfl hd (by simpa using hr)
    (by simpa using ht) hl
  have he : v = u*l.coeff 3 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 t.unit)
    simp only [pow_one] at hv
    linear_combination -hv
  have hh := t.high hf hg rfl rfl
  norm_num at hh
  rw [eq_div_iff (by simp [t.unit])] at hh
  have hJ : J = u^5*(f.coeff 5*g.coeff 7) := by linear_combination -hh/2
  rw [he,hJ]
  unfold Law
  have hx := jet_law t.jet hl hf hg
  unfold Law at hx
  linear_combination u^10*hx

theorem opposite (h : Law (v^4*u) J) (k : Law (w^4*(-u)) J)
    (hj : J ≠ 0) (he : v+w = 0) : False := by
  rw [show w = -v by linear_combination he] at k
  unfold Law at h k
  have h₀ : v^4*u = 0 := by
    apply mul_right_cancel₀ hj
    linear_combination (h-k)/4
  rw [h₀] at h
  simp [hj] at h

end J2.GD.Five23
