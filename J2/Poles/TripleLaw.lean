module

public import J2.Poles.Leading
public import J2.HundredEight.FourTerminal

/-!
# Local residue of a terminal triple point of type 3:4

Writing u for the leading coefficient of the common factor, v for the
residue, and J for the local source, the invariant T = u²v⁵ satisfies
100 T² + 60 JT + 3 J² = 0. No choices of fifth roots are needed.
-/

@[expose] public section
noncomputable section
namespace J2.Poles

def TripleLaw {K : Type*} [Field K] (J u v : K) : Prop :=
  3*J^2 + 60*J*(u^2*v^5) + 100*(u^2*v^5)^2 = 0

variable {K : Type*} [Field K] [CharZero K] {u v J : K}

theorem TripleLaw.ne (h : TripleLaw J u v) (hj : J ≠ 0) : v ≠ 0 := by
  rintro rfl
  exact mul_ne_zero (by norm_num : (3:K) ≠ 0) (pow_ne_zero 2 hj)
    (by simpa [TripleLaw] using h)

namespace Triple

structure Parameters (J u v a b d e f : K) : Prop where
  law : TripleLaw J u v
  a₅ : a = 3*v*u^2
  b₈ : d = 4*v*u^3
  b₄ : e = 4/3*b*u+2*v^2*u^2
  b₀ : f = 4/3*v*(b-v^2*u)
  quad : 2*b^2-12*b*v^2*u+15*v^4*u^2 = 0
  source : J = -(4/3)*v*b*(b-v^2*u)

theorem parameters {a b d e f l : K} (hu : u ≠ 0)
    (h₀ : b*f = -J) (h₄ : 2*b*e = 5*a*f) (h₈ : 5*b*d-2*a*e = 9*u^3*f)
    (h₁₂ : 8*b*u^4+a*d = 6*u^3*e) (h₁₆ : 4*a*u^4 = 3*u^3*d)
    (hR : v*u^3 + a*l = d) (hL : u^3*l = u^4) : Parameters J u v a b d e f := by
  have hl : l = u := mul_left_cancel₀ (pow_ne_zero 3 hu) (by rw [hL]; ring)
  subst l
  have ha : a = 3*v*u^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 4 hu)
    linear_combination h₁₆ - 3*u^3*hR
  subst a
  have hd : d = 4*v*u^3 := by linear_combination -hR
  subst d
  have he : e = 4/3*b*u + 2*v^2*u^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 3 hu)
    linear_combination -h₁₂/6
  subst e
  have hf : f = 4/3*v*(b-v^2*u) := by
    apply mul_left_cancel₀ (pow_ne_zero 3 hu)
    linear_combination -h₈/9
  subst f
  have hb : 2*b^2 - 12*b*v^2*u + 15*v^4*u^2 = 0 := by
    apply mul_left_cancel₀ hu
    linear_combination 3*h₄/4
  have hj : J = -(4/3)*v*b*(b-v^2*u) := by linear_combination h₀
  subst J
  refine ⟨?_,rfl,by ring,by ring,by ring,hb,by ring⟩
  unfold TripleLaw
  linear_combination 4/3*v^2*(2*b^2+8*b*v^2*u+5*v^4*u^2)*hb

open Polynomial

variable {A B R : Polynomial K}

set_option maxHeartbeats 1500000 in
theorem shape (hu : u ≠ 0) (ha : A.natDegree = 9) (hb : B.natDegree = 12)
    (hag : ∀ i ≤ 9, i ≠ 1 → i ≠ 5 → i ≠ 9 → A.coeff i = 0)
    (hbg : ∀ i ≤ 12, i ≠ 0 → i ≠ 4 → i ≠ 8 → i ≠ 12 → B.coeff i = 0)
    (hA : A.coeff 9 = u^3) (hB : B.coeff 12 = u^4)
    (he : 3*A*derivative B-4*derivative A*B = C (4*J))
    (hd : R.degree < 9) (hr : R.coeff 8 = v*A.coeff 9) (hv : A ∣ B-R) :
    Parameters J u v (A.coeff 5) (A.coeff 1) (B.coeff 8) (B.coeff 4) (B.coeff 0) := by
  obtain ⟨L,hL⟩ := hv
  have hne : A ≠ 0 := by intro h; rw [h,natDegree_zero] at ha; contradiction
  have hr' : R.natDegree ≤ 8 := by
    by_cases hz : R = 0
    · simp [hz]
    have hlt := (natDegree_lt_iff_degree_lt hz).mpr (show R.degree < ↑(9:ℕ) from hd)
    omega
  have hl : L.natDegree ≤ 3 := by
    by_cases h : L = 0
    · simp [h]
    have hh := natDegree_sub_le B R
    rw [hL,natDegree_mul hne h,ha] at hh
    omega
  have hA' (i : ℕ) (hi : 9 < i) : A.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hB' (i : ℕ) (hi : 12 < i) : B.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hL' (i : ℕ) (hi : 3 < i) : L.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hR' (i : ℕ) (hi : 8 < i) : R.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have ht := congrArg (fun p : Polynomial K => p.coeff 8) hL
  have hs := congrArg (fun p : Polynomial K => p.coeff 12) hL
  rw [mul_assoc,mul_assoc (4:Polynomial K)] at he
  have e₀ := congrArg (fun p : Polynomial K => p.coeff 0) he
  have e₄ := congrArg (fun p : Polynomial K => p.coeff 4) he
  have e₈ := congrArg (fun p : Polynomial K => p.coeff 8) he
  have e₁₂ := congrArg (fun p : Polynomial K => p.coeff 12) he
  have e₁₆ := congrArg (fun p : Polynomial K => p.coeff 16) he
  simp only [coeff_sub,coeff_ofNat_mul,coeff_C,coeff_product,coeff_derivative,Finset.sum_range_succ]
    at e₀ e₄ e₈ e₁₂ e₁₆ ht hs
  norm_num at e₀ e₄ e₈ e₁₂ e₁₆ ht hs
  simp (disch := decide) only [hA',hB',hL',hR',hag,hbg,hr,hA,hB,
    mul_zero,zero_mul,add_zero,zero_add,sub_zero] at e₀ e₄ e₈ e₁₂ e₁₆ ht hs
  apply parameters (a := A.coeff 5) (b := A.coeff 1) (d := B.coeff 8) (e := B.coeff 4)
    (f := B.coeff 0) (l := L.coeff 3) hu
  · linear_combination -e₀/4
  · linear_combination e₄/4
  · linear_combination e₈/4
  · linear_combination e₁₂/4
  · linear_combination e₁₆/4
  · linear_combination -ht
  · linear_combination -hs

theorem coefficient (hu : u ≠ 0) (ha : A.natDegree = 9) (hb : B.natDegree = 12)
    (hag : ∀ i ≤ 9, i ≠ 1 → i ≠ 5 → i ≠ 9 → A.coeff i = 0)
    (hbg : ∀ i ≤ 12, i ≠ 0 → i ≠ 4 → i ≠ 8 → i ≠ 12 → B.coeff i = 0)
    (hA : A.coeff 9 = u^3) (hB : B.coeff 12 = u^4)
    (he : 3*A*derivative B-4*derivative A*B = C (4*J))
    (hd : R.degree < 9) (hr : R.coeff 8 = v*A.coeff 9) (hv : A ∣ B-R) :
    TripleLaw J u v := by
  exact (shape hu ha hb hag hbg hA hB he hd hr hv).law

end Triple
end J2.Poles
