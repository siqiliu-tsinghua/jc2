module

public import J2.Ninefold.Normalize

/-! # Integral square-root jets and the two blocks of missing coefficients -/

@[expose] public section
noncomputable section
namespace J2.Ninefold
open Polynomial GD

open Good

variable {R S : Type*} [CommRing R] [CommRing S] {F G U V : Polynomial R} {q : ℕ}

theorem cancel (hf : F.coeff 0 = 1) (h : Agree q (U*F) (V*F)) : Agree q U V := by
  obtain ⟨Z,hz⟩ := inverse_jet hf q
  rw [mul_comm] at hz
  have he := h.mul (Agree.refl Z)
  rw [mul_assoc,mul_assoc] at he
  have hl (P : Polynomial R) : Agree q (P*(F*Z)) P := by
    simpa using (Agree.refl P).mul hz
  exact ((hl _).symm.trans he).trans (hl _)

structure Root (U F G : Polynomial R) : Prop where
  first : U.coeff 0 = 1
  quotient : Agree 22 (U*F) G
  square : Agree 22 (U^2) F
  cube : Agree 22 (U^3) G

theorem at_zero_mul (U F : Polynomial R) : (U*F).coeff 0 = U.coeff 0*F.coeff 0 := by
  simp [coeff_zero_eq_eval_zero]

theorem Model.root (h : Model F G) : ∃ U, Root U F G := by
  obtain ⟨U,hu⟩ := quotient_jet h.left 22 G
  have hh := hu.coeff (by decide : 0 < 22)
  rw [at_zero_mul,h.left,h.right,mul_one] at hh
  have hs : Agree 22 (U^2) F := by
    apply cancel (F := F^2) (by rw [sq,at_zero_mul,h.left,one_mul])
    rw [← mul_pow,← pow_succ']
    exact (hu.pow 2).trans h.agree
  refine ⟨U,hh,hu,hs,?_⟩
  rw [pow_succ']
  exact ((Agree.refl U).mul hs).trans hu

theorem Root.map (h : Root U F G) (φ : R →+* S) :
    Root (U.map φ) (F.map φ) (G.map φ) := by
  refine ⟨by rw [coeff_map,h.first,map_one],?_,?_,?_⟩
  · simpa only [Polynomial.map_mul] using h.quotient.map φ
  · simpa only [Polynomial.map_pow] using h.square.map φ
  simpa only [Polynomial.map_pow] using h.cube.map φ

theorem Root.linear [IsDomain R] [CharZero R] (h : Root U F G) (hf : F.coeff 1 = 10) :
    U.coeff 1 = 5 := by
  have he := h.square.coeff (by decide : 1 < 22)
  rw [sq,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => U.coeff i*U.coeff j)] at he
  norm_num [hf,h.first,Finset.sum_range_succ] at he
  apply mul_left_cancel₀ (show (2:R) ≠ 0 by norm_num)
  linear_combination he

theorem Root.gaps (h : Root U F G) (hm : Model F G) :
    (∀ i : ℕ, 10 ≤ i → i < 22 → (U^2).coeff i = 0) ∧
    (∀ i : ℕ, 14 ≤ i → i < 22 → (U^3).coeff i = 0) := by
  constructor
  · intro i hi hj
    rw [h.square.coeff hj,coeff_eq_zero_of_natDegree_lt (hm.first.trans_lt hi)]
  intro i hi hj
  rw [h.cube.coeff hj,coeff_eq_zero_of_natDegree_lt (hm.second.trans_lt hi)]

theorem Root.compare {K : Type*} [Field K] {f g u v : Polynomial K} {i : ℕ}
    (h : Root u f g) (hv : Agree i (v^2) f) (hi : i ≤ 22)
    (hz : v.coeff 0 = 1) (hn : (2:K) ≠ 0) : Agree i u v := by
  have he := (h.square.lower hi).trans hv.symm
  have hs : (u+v).eval 0 ≠ 0 := by
    rw [← coeff_zero_eq_eval_zero,coeff_add,h.first,hz,one_add_one_eq_two]; exact hn
  rw [Agree,sq_sub_sq,xpow_cancel hs] at he
  exact he

end J2.Ninefold
