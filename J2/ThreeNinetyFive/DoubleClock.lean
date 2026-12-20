module

public import J2.ThreeNinetyFive.DoubleAngle
import J2.ThreeEightyNine.Mother

/-! # A cubic and a quadratic from the clock at the three double roots -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyFive.Doubles
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W G : Plane K} {z w a b c d e J u v : K} {f g A B L S : K[X]} {i j : ℕ}

open scoped Classical
open GD ThreeEightyNine.Triples
variable {T₀ : Finset K}

def contact (A B : K[X]) := 5*(GD.radial A*B) - A*B - 7*(A*GD.radial B)

omit [IsAlgClosed K] in
theorem factor (h : Clock 6 7 (nodes T₀^2*X) S 1) (hc : T₀.card = 3) (hn : 0 ∉ T₀) :
    ∃ B : K[X], B.natDegree = 2 ∧ contact (nodes T₀) B = 1 := by
  have hx := (h.at_root (show (nodes T₀^2*X).IsRoot 0 by simp [IsRoot])).1
  obtain ⟨L,hL⟩ := X_dvd_iff.mpr (show S.coeff 0 = 0 by rw [coeff_zero_eq_eval_zero]; exact hx)
  have hT : nodes T₀ ∣ L := by
    unfold nodes
    apply Finset.prod_dvd_of_coprime
      (fun _ _ _ _ hne => pairwise_coprime_X_sub_C (s := id) Function.injective_id hne)
    intro z hz
    have he : z ≠ 0 := fun e => hn (e ▸ hz)
    have hz' : S.eval z = 0 :=
      (h.at_root (by simp [IsRoot,nodes_split hz] : (nodes T₀^2*X).IsRoot z)).1
    rw [hL,eval_mul,eval_X] at hz'
    exact dvd_iff_isRoot.mpr ((mul_eq_zero.mp hz').resolve_left he)
  obtain ⟨B,rfl⟩ := hT
  have hB : B ≠ 0 := fun e => h.nonzero (by rw [hL,e,mul_zero,mul_zero])
  have hd : S.natDegree = 1+(3+B.natDegree) := by
    rw [hL,natDegree_mul X_ne_zero (mul_ne_zero (nodes_monic T₀).ne_zero hB),
      natDegree_X,natDegree_mul (nodes_monic T₀).ne_zero hB,nodes_degree,hc]
  have hd' : (nodes T₀^2*X).natDegree = 7 := by
    rw [natDegree_mul (pow_ne_zero _ (nodes_monic T₀).ne_zero) X_ne_zero,
      natDegree_X,natDegree_pow,nodes_degree,hc]
  have hd'' := h.degree (by omega) (by omega)
  refine ⟨B,by omega,?_⟩
  have he := h.eqn
  rw [hL,derivative_mul,derivative_pow,derivative_X,derivative_mul,derivative_X,
    derivative_mul,map_one] at he
  norm_num [map_ofNat] at he
  apply mul_left_cancel₀ h.nz
  unfold contact GD.radial
  linear_combination he


structure Equations (a b c d e : K) : Prop where
  h₄ : -5*a+7*d = 0
  h₃ : -10*b+2*a*d+14*e = 0
  h₂ : -15*c-3*b*d+9*a*e = 0
  h₁ : -8*c*d+4*b*e = 0
  nz : c ≠ 0

omit [IsAlgClosed K] [CharZero K] in
theorem equations (hm : A.Monic) (hd : A.natDegree = 3) (hn : A.eval 0 ≠ 0)
    (hb : B.natDegree = 2) (he : contact A B = 1) :
    Equations (A.coeff 2) (A.coeff 1) (A.coeff 0) (B.coeff 1/B.coeff 2)
      (B.coeff 0/B.coeff 2) := by
  have h₄ : B.coeff 2 ≠ 0 := by
    rw [← hb,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (fun e => by simp [e] at hb)
  have ha : A.coeff 3 = 1 := hd ▸ hm.coeff_natDegree
  have ha4 := coeff_eq_zero_of_natDegree_lt (by omega : A.natDegree < 4)
  have hb3 := coeff_eq_zero_of_natDegree_lt (by omega : B.natDegree < 3)
  have hb4 := coeff_eq_zero_of_natDegree_lt (by omega : B.natDegree < 4)
  have aux (n : ℕ) := congrArg (fun L : K[X] => L.coeff n) he
  have e1 := aux 1
  have e2 := aux 2
  have e3 := aux 3
  have e4 := aux 4
  simp only [contact,coeff_ofNat_mul,coeff_sub] at e1 e2 e3 e4
  norm_num [conv,coeff_one,Finset.sum_range_succ,GD.radial_coeff,ha,ha4,hb3,hb4] at e1 e2 e3 e4
  refine ⟨?_,?_,?_,?_,by rwa [coeff_zero_eq_eval_zero]⟩
  · field_simp; linear_combination e4
  · field_simp; linear_combination e3
  · field_simp; linear_combination e2
  · field_simp; linear_combination e1

omit [IsAlgClosed K] in
theorem Equations.classify (h : Equations a b c d e) :
    a ≠ 0 ∧ (b = 2*a^2/7 ∧ c = a^3/49 ∨ b = 3*a^2/7 ∧ c = 3*a^3/49) := by
  obtain ⟨h₄,h₃,h₂,h₁,hn⟩ := h
  have hd : d = 5*a/7 := by linear_combination h₄/7
  subst d
  have he : e = (35*b-5*a^2)/49 := by linear_combination h₃/14
  subst e
  have hc : c = (14*a*b-3*a^3)/49 := by linear_combination -h₂/15
  subst c
  have ha : a ≠ 0 := by rintro rfl; simp at hn
  have hm : (b-2*a^2/7)*(b-3*a^2/7) = 0 := by linear_combination 7*h₁/20
  refine ⟨ha,?_⟩
  rcases mul_eq_zero.mp hm with h|h
  · left; exact ⟨sub_eq_zero.mp h,by rw [sub_eq_zero.mp h]; ring⟩
  · right; exact ⟨sub_eq_zero.mp h,by rw [sub_eq_zero.mp h]; ring⟩

end J2.ThreeNinetyFive.Doubles
