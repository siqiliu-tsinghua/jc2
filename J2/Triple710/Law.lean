module

public import J2.GD.Triple25

/-! # The local invariant of a 7 to 10 triple on the ten-step grid -/

@[expose] public section
noncomputable section
namespace J2.Triple710
open Polynomial Residue Poles
open scoped Classical

def Law {K : Type*} [Field K] (J u v : K) : Prop :=
  177147*J^2 + 918540*J*(u^2*v^5) + 700700*(u^2*v^5)^2 = 0

variable {K : Type*} [Field K] [CharZero K] {u v J : K} {A B R : K[X]}

theorem Law.ne (h : Law J u v) (hj : J ≠ 0) : v ≠ 0 := by
  rintro rfl
  exact mul_ne_zero (by norm_num : (177147:K) ≠ 0) (pow_ne_zero 2 hj)
    (by simpa [Law] using h)

theorem invariant {a b c d e l : K} (hu : u ≠ 0)
    (h₁ : 7*c = 10*a) (h₂ : 14*d = 3*a*c + 20*b)
    (h₃ : 21*e = -4*a*d + 13*b*c) (h₄ : 0 = -11*a*e + 6*b*d)
    (hl : 7*l = 3*a) (hv : u^10*l = v*u^7)
    (hj : -1*b*e = 10*J/(u^7*u^10*10)) : Law J u v := by
  have ha : a = 7*l/3 := by linear_combination -hl/3
  have ht : v = u^3*l := by
    apply mul_right_cancel₀ (pow_ne_zero 7 hu)
    linear_combination -hv
  subst a v
  have hc : c = 10*l/3 := by linear_combination h₁/7
  subst c
  have hd : d = 5*l^2/3 + 10*b/7 := by linear_combination h₂/14
  subst d
  have he : e = -20*l^3/27+10*l*b/7 := by linear_combination h₃/21
  subst e
  have hq : 539*l^4-756*l^2*b+243*b^2 = 0 := by linear_combination -567*h₄/20
  have hJ : J = -u^17*b*(-20*l^3/27+10*l*b/7) := by
    rw [eq_div_iff (by norm_num [hu])] at hj
    linear_combination -hj/10
  subst J
  unfold Law
  linear_combination 100*u^34*l^2*(637*l^4+1512*l^2*b+729*b^2)*hq/49

theorem terminal (h : EndForm 7 10 3 10 A B u (10*J)) (hj : J ≠ 0)
    (hd : R.degree < 21) (hr : R.coeff 20 = v*A.coeff 21) (ht : A ∣ B-R) :
    Law J u v := by
  obtain ⟨f,g,t⟩ := h.compress (by norm_num [hj]) (by decide) (by decide) (by decide) (q := 5) rfl
  have hf : f.natDegree ≤ 2 := by have := t.small.low; omega
  have hg : g.natDegree ≤ 3 := by have := t.large.low; omega
  obtain ⟨l,hl⟩ := GD.jet_exists 3 2 (by decide : 0 < 7) t.jet.base
  have hv := t.coefficient (j := 1) (p := 1) (w := 0) (d := 1) (v := v)
    (by decide) (by decide) (by decide) rfl rfl hd (by simpa using hr) (by simpa using ht) hl
  have h₁ := t.jet.first_coeff (by decide)
  have h₂ := t.jet.quadratic hf 0 (by decide)
  have h₃ := t.jet.quadratic hf 1 (by decide)
  have h₄ := t.jet.quadratic hf 2 (by decide)
  have hh := t.high hf hg rfl rfl
  have h₅ := hl.first_coeff (by decide)
  have h₀ : g.coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero,t.jet.value]
  have hz : g.coeff 4 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  norm_num [h₀,hz] at h₁ h₂ h₃ h₄ h₅ hv hh
  apply invariant (a := f.coeff 1) (b := f.coeff 2) (c := g.coeff 1) (d := g.coeff 2)
    (e := g.coeff 3) t.unit h₁ _ _ _ h₅ hv
  · linear_combination hh
  · linear_combination h₂
  · linear_combination h₃
  · linear_combination h₄

end J2.Triple710
