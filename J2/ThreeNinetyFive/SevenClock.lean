module

public import J2.Poles.DirectCover
import J2.ThreeEightyNine.Mother

/-! # The quartic position constraint for two triple roots at height seven -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyFive.Seventh
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K]
    {f g A B R S F G : K[X]} {a b c d u v J x y z t : K} {n : ℕ}

open scoped Classical
open GD ThreeEightyNine.Triples
variable {T₀ : Finset K}

def contact (A B : K[X]) := 11*(GD.radial A*B) - A*B - 7*(A*GD.radial B)

theorem factor (h : Clock 6 7 (nodes T₀^3*X) S 1) (hc : T₀.card = 2) (hn : 0 ∉ T₀) :
    ∃ B : K[X], B.natDegree = 3 ∧ contact (nodes T₀) B = 1 := by
  have hx := (h.at_root (show (nodes T₀^3*X).IsRoot 0 by simp [IsRoot])).1
  obtain ⟨L,hL⟩ := X_dvd_iff.mpr (show S.coeff 0 = 0 by rw [coeff_zero_eq_eval_zero]; exact hx)
  have hT : nodes T₀ ∣ L := by
    unfold nodes
    apply Finset.prod_dvd_of_coprime
      (fun _ _ _ _ hne => pairwise_coprime_X_sub_C (s := id) Function.injective_id hne)
    intro z hz
    have he : z ≠ 0 := fun e => hn (e ▸ hz)
    have hz' : S.eval z = 0 :=
      (h.at_root (by simp [IsRoot,nodes_split hz] : (nodes T₀^3*X).IsRoot z)).1
    rw [hL,eval_mul,eval_X] at hz'
    exact dvd_iff_isRoot.mpr ((mul_eq_zero.mp hz').resolve_left he)
  obtain ⟨B,rfl⟩ := hT
  have hB : B ≠ 0 := fun e => h.nonzero (by rw [hL,e,mul_zero,mul_zero])
  have hd : S.natDegree = 1+(2+B.natDegree) := by
    rw [hL,natDegree_mul X_ne_zero (mul_ne_zero (nodes_monic T₀).ne_zero hB),
      natDegree_X,natDegree_mul (nodes_monic T₀).ne_zero hB,nodes_degree,hc]
  have hd' : (nodes T₀^3*X).natDegree = 7 := by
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


theorem equations (hm : A.Monic) (hd : A.natDegree = 2)
    (hb : B.natDegree = 3) (he : contact A B = 1) :
    5*(A.coeff 1)^4 - 42*(A.coeff 1)^2*A.coeff 0 + 98*(A.coeff 0)^2 = 0 := by
  have ha : A.coeff 2 = 1 := hd ▸ hm.coeff_natDegree
  have ha3 := coeff_eq_zero_of_natDegree_lt (by omega : A.natDegree < 3)
  have ha4 := coeff_eq_zero_of_natDegree_lt (by omega : A.natDegree < 4)
  have hb4 := coeff_eq_zero_of_natDegree_lt (by omega : B.natDegree < 4)
  have aux (n : ℕ) := congrArg (fun L : K[X] => L.coeff n) he
  have e0 := aux 0
  have e1 := aux 1
  have e2 := aux 2
  have e3 := aux 3
  have e4 := aux 4
  simp only [contact,coeff_ofNat_mul,coeff_sub] at e0 e1 e2 e3 e4
  norm_num [conv,coeff_one,Finset.sum_range_succ,GD.radial_coeff,ha,ha3,ha4,hb4] at e0 e1 e2 e3 e4
  have h₀ : B.coeff 0 ≠ 0 := by intro hz; simp [hz] at e0
  apply mul_left_cancel₀ h₀
  linear_combination
    10*(A.coeff 0)^3*e4 - 5*A.coeff 1*(A.coeff 0)^2*e3 +
    (14/3*(A.coeff 0)^2+4/3*(A.coeff 1)^2*A.coeff 0)*e2 +
    ((A.coeff 1)^3/2-7*A.coeff 1*A.coeff 0)*e1

end J2.ThreeNinetyFive.Seventh
