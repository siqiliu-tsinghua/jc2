module

public import J2.FourClusters.Quartic

/-! # Finite simple-root lifting and interpolation at the four centres -/

@[expose] public section
noncomputable section
namespace J2.FourClusters
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K]
    {P Q H R U V T W G A B D E : Plane K} {J u v w p q z a b l c : K}
    {f g L M : K[X]} {m n i j k N : ℕ}

variable {d e r s t : K}


open GD (Agree)
open MvPolynomial (pderiv)

variable {ζ μ η : Fin 4 → K[X]} {ξ : Fin 4 → K}

theorem at_zero (h : Agree n f g) (hn : 0 < n) : f.eval 0 = g.eval 0 := by
  rw [← coeff_zero_eq_eval_zero,← coeff_zero_eq_eval_zero,h.coeff hn]

theorem at_add (f g : K[X]) (P : Plane K) :
    atCurve (f+g) P = atCurve f (translateY g P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [translateY]
  | add p q hp hq => simp [hp,hq]
  | mul_X p i ih =>
    rw [map_mul,map_mul,map_mul,ih]
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl|rfl
    · rw [show MvPolynomial.X 0 = x K from rfl]; simp [translateY]
    rw [show MvPolynomial.X 1 = y K from rfl]; simp [translateY]

theorem lift_at (hk : 0 < k) (h : X^k ∣ atCurve f U) (hn : (atCurve f (pderiv 1 U)).eval 0 ≠ 0)
    (hm : k ≤ m) : ∃ g, Agree k g f ∧ X^m ∣ atCurve g U := by
  induction m,hm using Nat.le_induction with
  | base => exact ⟨f,.refl _,h⟩
  | succ n hl ih =>
    obtain ⟨g,hg,L,hL⟩ := ih
    let D := atCurve g (pderiv 1 U)
    have hd : D.eval 0 ≠ 0 :=
      (at_zero (congr_curve hg (pderiv 1 U)) hk).trans_ne hn
    let c := -L.eval 0 / D.eval 0
    have he : X ∣ L+C c*D := by
      rw [X_dvd_iff,coeff_zero_eq_eval_zero,eval_add,eval_mul,eval_C,show c = _ from rfl,
        div_mul_cancel₀ _ hd,add_neg_cancel]
    have hv : Agree k (g+X^n*C c) g := by
      unfold Agree
      rw [add_sub_cancel_left]
      exact (pow_dvd_pow _ hl).trans (dvd_mul_right _ _)
    refine ⟨_,hv.trans hg,?_⟩
    obtain ⟨T,ht⟩ := taylor U (along (X^n*C c))
    rw [at_add,translateY,ht]
    simp only [map_add,map_mul,map_pow,atCurve_along,hL]
    rw [mul_assoc,← mul_add]
    apply dvd_add
    · rw [pow_succ]
      exact mul_dvd_mul (dvd_refl _) he
    rw [mul_pow,← pow_mul]
    exact (pow_dvd_pow X (by omega : n+1 ≤ n*2)).trans
      (dvd_mul_of_dvd_left (dvd_mul_right ..) _)

theorem lift_curve (h : X^7 ∣ atCurve f U) (hn : (atCurve f (pderiv 1 U)).eval 0 ≠ 0)
    (hm : 7 ≤ m) : ∃ g, Agree 7 g f ∧ X^m ∣ atCurve g U :=
  lift_at (by decide) h hn hm

structure Lifted (U : Plane K) (ζ η : Fin 4 → K[X]) : Prop where
  close : ∀ i, Agree 7 (η i) (ζ i)
  root : ∀ i, X^64 ∣ atCurve (η i) U

theorem Quartic.lift (q : Quartic U ζ μ) (hn : mass ζ μ ≠ 0) :
    ∃ η, Lifted U ζ η := by
  have he (i : Fin 4) : ∃ g, Agree 7 g (ζ i) ∧ X^64 ∣ atCurve g U := by
    have ht := at_zero (q.slope i) (by decide)
    rw [eval_mul,eval_C] at ht
    exact lift_curve (q.fits i) (left_ne_zero_of_mul (ht.trans_ne hn)) (by decide)
  choose η ha hb using he
  exact ⟨η,ha,hb⟩

theorem Lifted.zero (l : Lifted U ζ η) (h : Family P Q J ξ ζ μ) (i : Fin 4) :
    (η i).eval 0 = ξ i := (at_zero (l.close i) (by decide)).trans (h.points i).zero

theorem four_roots (hs : Function.Injective ξ) (hf : f.natDegree ≤ 3)
    (he : ∀ i, f.eval (ξ i) = 0) : f = 0 :=
  eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hs he (by rw [Fintype.card_fin]; omega)

/-- Interpolation is used one row at a time, over the ground field. -/
theorem interpolate_at {η : Fin (k+1) → K[X]} (hs : Function.Injective (fun i => (η i).eval 0))
    (hl : Low R (k+1)) (h : ∀ i, X^n ∣ atCurve (η i) R) : x K^n ∣ R := by
  induction n generalizing R with
  | zero => simp
  | succ n ih =>
    have hb : border R = 0 := by
      refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hs ?_ ?_
      swap
      · have ht := (show Bound (axis 1) R k from hl.mono (by omega)).horizontal_degree 0
        rw [coeffX_zero] at ht
        rw [Fintype.card_fin]
        omega
      intro i
      rw [← atCurve_border,← coeff_zero_eq_eval_zero]
      exact X_pow_dvd_iff.mp (h i) 0 (by omega)
    obtain ⟨T,rfl⟩ := x_dvd hb
    rw [pow_succ']
    apply mul_dvd_mul (dvd_refl _) (ih ?_ ?_)
    · exact low_of_pad (n := 1) (by rwa [pow_one])
    intro i
    have ht := h i
    rwa [pow_succ',map_mul,atCurve_x,mul_dvd_mul_iff_left X_ne_zero] at ht

theorem interpolate (hs : Function.Injective (fun i => (η i).eval 0))
    (hl : Low R 4) (h : ∀ i, X^n ∣ atCurve (η i) R) : x K^n ∣ R :=
  interpolate_at (k := 3) hs hl h

end J2.FourClusters
