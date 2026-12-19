module

public import J2.ThreeEightyNine.Place
public import J2.Poles.Nodes
public import J2.GD.Positive.Theta
public import J2.Univariate.Clock

/-! # The cubic of triple roots satisfies the same six angle equations -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Triples
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V W G : Plane K} {f g F S : K[X]} {x₁ x₂ x₃ a b c d e p q r s u v w z J : K} {i j : ℕ}

open scoped Classical
open GD

variable {T : Finset K} {A B : K[X]}

def contact (A B : K[X]) := 7*(GD.radial A*B) - A*B - 5*(A*GD.radial B)

omit [IsAlgClosed K] in
theorem factor (h : Clock 4 5 (nodes T^3*X) S 1) (hc : T.card = 3) (hn : 0 ∉ T) :
    ∃ B : K[X], B.natDegree = 4 ∧ contact (nodes T) B = 1 := by
  have hx := (h.at_root (show (nodes T^3*X).IsRoot 0 by simp [IsRoot])).1
  obtain ⟨L,hL⟩ := X_dvd_iff.mpr (show S.coeff 0 = 0 by rw [coeff_zero_eq_eval_zero]; exact hx)
  have hT : nodes T ∣ L := by
    unfold nodes
    apply Finset.prod_dvd_of_coprime
      (fun _ _ _ _ hne => pairwise_coprime_X_sub_C (s := id) Function.injective_id hne)
    intro z hz
    have he : z ≠ 0 := fun e => hn (e ▸ hz)
    have hz' : S.eval z = 0 :=
      (h.at_root (by simp [IsRoot,nodes_split hz] : (nodes T^3*X).IsRoot z)).1
    rw [hL,eval_mul,eval_X] at hz'
    exact dvd_iff_isRoot.mpr ((mul_eq_zero.mp hz').resolve_left he)
  obtain ⟨B,rfl⟩ := hT
  have hB : B ≠ 0 := fun e => h.nonzero (by rw [hL,e,mul_zero,mul_zero])
  have hd : S.natDegree = 1+(3+B.natDegree) := by
    rw [hL,natDegree_mul X_ne_zero (mul_ne_zero (nodes_monic T).ne_zero hB),
      natDegree_X,natDegree_mul (nodes_monic T).ne_zero hB,nodes_degree,hc]
  have hd' : (nodes T^3*X).natDegree = 10 := by
    rw [natDegree_mul (pow_ne_zero _ (nodes_monic T).ne_zero) X_ne_zero,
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

omit [IsAlgClosed K] [CharZero K] in
theorem conv (A B : K[X]) (n : ℕ) :
    (A*B).coeff n = ∑ i ∈ Finset.range (n+1), A.coeff i*B.coeff (n-i) := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => A.coeff i*B.coeff j)]

omit [IsAlgClosed K] [CharZero K] in
theorem equations (hm : A.Monic) (hd : A.natDegree = 3) (hn : A.eval 0 ≠ 0)
    (hb : B.natDegree = 4) (he : contact A B = 1) :
    Triple364.Angle (A.coeff 2) (A.coeff 1) (A.coeff 0) (B.coeff 3/B.coeff 4)
      (B.coeff 2/B.coeff 4) (B.coeff 1/B.coeff 4) (B.coeff 0/B.coeff 4) := by
  have h₄ : B.coeff 4 ≠ 0 := by
    rw [← hb,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (fun e => by simp [e] at hb)
  have ha : A.coeff 3 = 1 := hd ▸ hm.coeff_natDegree
  have ha4 := coeff_eq_zero_of_natDegree_lt (by omega : A.natDegree < 4)
  have ha5 := coeff_eq_zero_of_natDegree_lt (by omega : A.natDegree < 5)
  have ha6 := coeff_eq_zero_of_natDegree_lt (by omega : A.natDegree < 6)
  have hb5 := coeff_eq_zero_of_natDegree_lt (by omega : B.natDegree < 5)
  have hb6 := coeff_eq_zero_of_natDegree_lt (by omega : B.natDegree < 6)
  have aux (n : ℕ) := congrArg (fun L : K[X] => L.coeff n) he
  have e1 := aux 1
  have e2 := aux 2
  have e3 := aux 3
  have e4 := aux 4
  have e5 := aux 5
  have e6 := aux 6
  simp only [contact,coeff_ofNat_mul,coeff_sub] at e1 e2 e3 e4 e5 e6
  norm_num [conv,coeff_one,Finset.sum_range_succ,GD.radial_coeff,ha,ha4,ha5,ha6,hb5,hb6]
    at e1 e2 e3 e4 e5 e6
  refine ⟨?_,?_,?_,?_,?_,?_,by rwa [coeff_zero_eq_eval_zero]⟩
  · field_simp; linear_combination -e6
  · field_simp; linear_combination -e5
  · field_simp; linear_combination -e4
  · field_simp; linear_combination -e3
  · field_simp; linear_combination -e2
  · field_simp; linear_combination -e1

omit [IsAlgClosed K] [CharZero K] in
theorem cubic (hm : A.Monic) (hd : A.natDegree = 3) :
    A = X^3+C (A.coeff 2)*X^2+C (A.coeff 1)*X+C (A.coeff 0) := by
  have ha : A.coeff 3 = 1 := hd ▸ hm.coeff_natDegree
  conv_lhs => rw [A.as_sum_range_C_mul_X_pow,hd]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,ha,map_one]
  ring

omit [IsAlgClosed K] in
theorem clash (h : Clock 4 5 (nodes T^3*X) S 1) (hc : T.card = 3) (hn : 0 ∉ T)
    (hw : ∀ z ∈ T, ∃ t, Color t ∧ t*z^5*(derivative (nodes T)).eval z = w) :
    False := by
  obtain ⟨B,hb,he⟩ := factor h hc hn
  have hd := (nodes_degree T).trans hc
  have hm := nodes_monic T
  have ha := equations hm hd (nodes_eval hn) hb he
  have hF := cubic hm hd
  let a := (nodes T).coeff 2
  let b := (nodes T).coeff 1
  have hn' : a ≠ 0 := ha.first
  have aux (z : K) (hz : z ∈ T) : ∃ t, Color t ∧ tone (b/a^2) (z/a) t = w/a^7 := by
    obtain ⟨t,ht,ht'⟩ := hw z hz
    refine ⟨t,ht,?_⟩
    have hh : (derivative (nodes T)).eval z = 3*z^2+2*a*z+b := by
      conv_lhs => rw [hF]
      simp [derivative_pow,map_ofNat,a,b]
      ring
    rw [← ht',hh,tone]
    field_simp
  obtain ⟨x,y,z,hxy,hxz,hyz,ht⟩ := Finset.card_eq_three.mp hc
  obtain ⟨d,hd,hd'⟩ := aux x (by simp [ht])
  obtain ⟨e,he,he'⟩ := aux y (by simp [ht])
  obtain ⟨u,hu,hu'⟩ := aux z (by simp [ht])
  refine incompatible ha.normalize ?_ hd he hu hd' he' hu'
  intro t
  have hm' : nodes T = (X-C x)*((X-C y)*(X-C z)) := by
    rw [ht]
    simp [nodes,hxy,hxz,hyz]
  have eq := congrArg (eval (a*t)) (hm'.symm.trans hF)
  simp only [eval_mul,eval_sub,eval_C,eval_X,eval_pow,eval_add] at eq
  change t^3+t^2+b/a^2*t+(nodes T).coeff 0/a^3 = (t-x/a)*(t-y/a)*(t-z/a)
  field_simp
  unfold a b at *
  linear_combination -eq

end J2.ThreeEightyNine.Triples
