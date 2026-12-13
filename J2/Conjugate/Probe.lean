module

public import J2.Conjugate.Fit
public import J2.Eleven.Regular

/-! # Transport of a regular light center through the quadratic coordinate -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.Conjugate
open Eleven Residue Light QuadraticChart

variable {K : Type*} [Field K] {P Q R U V W : Plane K} {n m l k i j : ℕ}
  {d e : Exponent} {J c z : K} {f : Polynomial K}
variable {a : ℕ} {H D T I : Plane K}

theorem build_probe (c : K) (ha : 0 < a) (hn : 0 < n)
    (hu : (border U).eval 0 ≠ 0) (hs : (Polynomial.derivative (border U)).eval 0 ≠ 0) :
    ∃ v : Probe K, border v.T = border U ∧
      Deep a n (v.T - v.app (den c)*U) ∧
      Deep a n (v.T^2 - v.app (den c)*(U^2-C c*x K)) := by
  obtain ⟨A,hA⟩ := inverse_to ha hu rfl n
  let T := U-C c*x K*A
  have ht : border T = border U := by simp [T]
  have hne : (border (T^2*U^2)).eval 0 ≠ 0 := by simp [ht,hu]
  obtain ⟨I,hI⟩ := inverse_to ha hne rfl n
  have hi : (border I).eval 0 ≠ 0 := by
    intro he
    have hh := hI.coeff (i := 0) (by omega)
    simp [Polynomial.coeff_zero_eq_eval_zero,he] at hh
  let v : Probe K := ⟨I,T,hi,ht ▸ hs⟩
  have hw : v.app (den c) = 1-C c*(x K*I)*T^2 := by simp [v,Probe.app,den]
  let D := U^2-C c*x K
  have hd : Deep a n (T*U-D) := by
    apply hA.dvd
    refine ⟨C c*x K,?_⟩
    dsimp [D,T]; ring
  have he : Deep a n (D-v.app (den c)*U^2) := by
    apply hI.dvd
    refine ⟨-(C c*x K),?_⟩
    rw [hw]; dsimp [D]; ring
  have hv : Deep a n (T-v.app (den c)*U) := by
    apply Deep.cancel (Q := U) _ ha hu
    rw [show (T-v.app (den c)*U)*U = T*U-D+(D-v.app (den c)*U^2) by ring]
    exact hd.add he
  refine ⟨v,ht,hv,?_⟩
  change Deep a n (T^2-v.app (den c)*D)
  rw [show T^2-v.app (den c)*D =
      (T-v.app (den c)*U)*T+v.app (den c)*(T*U-D) by ring]
  exact (hv.dvd (dvd_mul_right _ _)).add (hd.dvd (dvd_mul_left _ _))

theorem deep_pair (h : Deep a n (P-Q)) (g : Deep a n (U-V)) (i j : ℕ) :
    Deep a n (P^i*U^j-Q^i*V^j) := by
  rw [show P^i*U^j-Q^i*V^j = (P^i-Q^i)*U^j+Q^i*(U^j-V^j) by ring]
  exact (h.dvd (dvd_mul_of_dvd_left (sub_dvd_pow_sub_pow _ _ _) _)).add
    (g.dvd (dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow _ _ _) _))

theorem numerator_deep {v : Probe K} (hh : Bound ordinary H 18)
    (hu : Deep a n (v.T-v.app (den c)*U))
    (hd : Deep a n (v.T^2-v.app (den c)*D))
    (hp : Deep a n (subst D U H)) : Deep a n (v.app (numerator c H)) := by
  let B := v.app (den c)
  suffices he : Deep a n (v.app (numerator c H)-B^18*subst D U H) by
    have hv := he.add (hp.dvd (dvd_mul_left _ (B^18)))
    rwa [sub_add_cancel] at hv
  unfold numerator
  conv =>
    arg 3; rhs; rhs; rw [H.as_sum]
  rw [map_sum,map_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply bound_sum
  intro d ht
  have hdeg := hh _ ht
  rw [wt_ordinary,degree_pair] at hdeg
  have hB : B^18 = B^(18-(d 0+d 1))*B^(d 0+d 1) := by
    rw [← pow_add,Nat.sub_add_cancel (by omega)]
  have he := deep_pair hd hu (d 0) (d 1)
  have hx : v.app (C (H.coeff d)) = C (H.coeff d) := subst_C ..
  have hy : v.app (y K) = v.T := subst_y ..
  rw [monomial_pair,map_mul,map_mul,map_pow,map_pow,hx,hy,map_mul,map_mul,map_pow,map_pow,
    subst_C,subst_x,subst_y,pow_add,pow_mul,hB,pow_add]
  apply he.dvd
  refine ⟨C (H.coeff d)*B^(18-(d 0+d 1)),?_⟩
  dsimp [B]
  rw [mul_pow,mul_pow]
  ring

theorem Chart.probe [CharZero K] [IsAlgClosed K] {γ : ℕ}
    (hw : Chart c H P W) (h : Data γ P Q R f J)
    (hh : Bound ordinary H 18) (he : P = subst (delta c) (y K) H) :
    ∃ v : Probe K, Deep 3 9 (v.app W) := by
  obtain ⟨U,hp,hu,hs⟩ := h.light
  rw [he,subst_subst,delta,map_sub,map_pow,map_mul,subst_C,subst_x,subst_y] at hp
  obtain ⟨v,hv,ht,hd⟩ := build_probe (a := 3) (n := 9) c (by decide) (by decide) hu hs
  have hh' := numerator_deep hh ht hd hp
  rw [hw.clear,map_mul,map_pow,show v.app (y K) = v.T from subst_y ..,mul_comm] at hh'
  exact ⟨v,hh'.cancel (by decide) (by simp [hv,hu])⟩

end J2.Conjugate
