module

public import J2.Crossing.Direct
public import J2.Coefficients.Shift

/-! # Monic normalization of a square / cube pair

The shared border is kept explicitly. Its chosen root of multiplicity t
will distinguish a genuine split from a pure power even after translations.
-/

@[expose] public section
noncomputable section
namespace J2

open MvPolynomial in
theorem localJac_scale {K : Type*} [Field K] (E F : ℤ) (P Q : Plane K) (a b : K) :
    localJac E F (C a*P) (C b*Q) = C (a*b)*localJac E F P Q := by
  simp only [localJac,radial,pderiv_C_mul,map_mul]
  ring

namespace Double

variable {K : Type*} [Field K] {P Q : Plane K} {d : ℤ} {m n t i j γ : ℕ} {J p q : K}
  {f G : Polynomial K} {z : K}

/-- Conditions on a shared border after reversal. -/
structure Mark (f : Polynomial K) (m t : ℕ) : Prop where
  ne : f ≠ 0
  degree : f.natDegree = m
  at_zero : f.eval 0 ≠ 0
  marked : ∃ z : K, f.rootMultiplicity z = t

/-- The two components after turning and normalizing their leading coefficients. -/
structure Pair (d : ℤ) (m γ i j t : ℕ) (P Q : Plane K) (f : Polynomial K) (J : K) : Prop where
  slope : 0 < γ
  hp : Level (dir 1 γ) P (2*m)
  hq : Level (dir 1 γ) Q (3*m)
  mark : Mark f m t
  monic : f.Monic
  first : border P = f^2
  second : border Q = f^3
  jn : J ≠ 0
  equation : localJac (2*d) (3*d) P Q = MvPolynomial.C J*(x K^i*y K^j)

open Polynomial in
theorem Mark.norm (h : Mark f m t) :
    Mark (f*C f.leadingCoeff⁻¹) m t := by
  have hn := inv_ne_zero (leadingCoeff_ne_zero.mpr h.ne)
  have he := mul_ne_zero h.ne (C_ne_zero.mpr hn)
  refine ⟨he,?_,?_,?_⟩
  · rw [natDegree_mul h.ne (C_ne_zero.mpr hn),natDegree_C,add_zero,h.degree]
  · rw [eval_mul,eval_C]; exact mul_ne_zero h.at_zero hn
  · obtain ⟨w,hw⟩ := h.marked
    exact ⟨w,by rw [rootMultiplicity_mul he,rootMultiplicity_C,add_zero,hw]⟩

open MvPolynomial

theorem normalize (hγ : 0 < γ) (hm : Mark f m t) (hp : p ≠ 0) (hq : q ≠ 0) (hj : J ≠ 0)
    (h₁ : Level (dir 1 γ) P (2*m)) (h₂ : Level (dir 1 γ) Q (3*m))
    (hf : border P = Polynomial.C p*f^2) (hg : border Q = Polynomial.C q*f^3)
    (he : localJac (2*d) (3*d) P Q = C J*(x K^i*y K^j)) :
    ∃ U V : Plane K, ∃ g : Polynomial K, ∃ κ : K, Pair d m γ i j t U V g κ := by
  let a := f.leadingCoeff⁻¹
  have hn : a ≠ 0 := inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hm.ne)
  let b := a^2/p
  let c := a^3/q
  refine ⟨C b*P,C c*Q,_,b*c*J,hγ,h₁.C_mul _,h₂.C_mul _,hm.norm,
    Polynomial.monic_mul_leadingCoeff_inv hm.ne,?_,?_,?_,?_⟩
  · rw [map_mul,border_C,hf,← mul_assoc,← map_mul,show b*p = a^2 from div_mul_cancel₀ _ hp,
      map_pow,mul_pow,mul_comm]
  · rw [map_mul,border_C,hg,← mul_assoc,← map_mul,show c*q = a^3 from div_mul_cancel₀ _ hq,
      map_pow,mul_pow,mul_comm]
  · exact mul_ne_zero (mul_ne_zero (div_ne_zero (pow_ne_zero _ hn) hp)
      (div_ne_zero (pow_ne_zero _ hn) hq)) hj
  · rw [localJac_scale,he,← mul_assoc,← map_mul]

theorem monic_slice (h : Level (dir 1 γ) P (n*m)) (hf : border P = f^n)
    (hm : f.Monic) (hd : f.natDegree = m) : slice P (n*m) = 1 := by
  have he : (f^n).natDegree = n*m := by rw [Polynomial.natDegree_pow,hd]
  rw [h.slice_corner,hf,← he,Polynomial.coeff_natDegree,(hm.pow _).leadingCoeff,map_one]

/-- Translated data. The old constant term is now read at G(0). -/
structure Depressed (d : ℤ) (m γ i j t : ℕ) (P Q : Plane K) (f G : Polynomial K)
    (J : K) : Prop where
  slope : 0 < γ
  hp : Level (dir 1 γ) P (2*m)
  hq : Level (dir 1 γ) Q (3*m)
  gp : G.natDegree ≤ γ
  first : border P = f^2
  degree : f.natDegree = m
  monic : f.Monic
  marked : ∃ z : K, f.rootMultiplicity z = t
  at_shift : f.eval (G.eval 0) ≠ 0
  topP : slice P (2*m) = 1
  nextP : slice P (2*m-1) = 0
  topQ : slice Q (3*m) = 1
  jn : J ≠ 0
  equation : localJac (2*d) (3*d) P Q = C J*(x K^i*moveY G^j)

theorem Pair.depress [CharZero K] (h : Pair d m γ i j t P Q f J) (hm : 0 < m) :
    ∃ U V : Plane K, ∃ g G : Polynomial K, Depressed d m γ i j t U V g G J := by
  let n := 2*m-1
  have hn : n+1 = 2*m := by unfold n; omega
  let b := slice P n
  let G := Polynomial.C ((n+1:K)⁻¹)*b
  have hc : (n+1:K) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
  have he : (n+1:Polynomial K)*G = b := by
    rw [show (n+1:Polynomial K) = Polynomial.C (n+1:K) by simp,show G = _ from rfl,
      ← mul_assoc,← map_mul,mul_inv_cancel₀ hc,map_one,one_mul]
  have hG : G.natDegree ≤ γ := by
    rw [show G = _ from rfl,Polynomial.natDegree_C_mul (inv_ne_zero hc)]
    apply h.hp.slice_degree
    rw [dir_one,← hn,Nat.cast_add,Nat.cast_one]
    exact le_of_eq (by ring)
  have hγ : (0:ℤ) < γ := by exact_mod_cast h.slope
  have hv : Bound (dir 1 γ) (moveY G) (dir 1 γ 1) :=
    (bound_y _ _).sub (along_degree hG γ)
  have hp := h.hp.axis_of_level hγ
  have hq := h.hq.axis_of_level hγ
  have h₁ := monic_slice h.hp h.first h.monic h.mark.degree
  have h₂ := monic_slice h.hq h.second h.monic h.mark.degree
  let l := Polynomial.X-Polynomial.C (G.eval 0)
  have hl : l.natDegree = 1 := Polynomial.natDegree_X_sub_C _
  refine ⟨subst (x K) (moveY G) P,subst (x K) (moveY G) Q,f.comp l,G,h.slope,
    h.hp.subst (bound_x _ _) hv,h.hq.subst (bound_x _ _) hv,hG,?_,?_,?_,?_,?_,?_,?_,?_,
    h.jn,moveY_source h.equation G⟩
  · rw [border_subst,h.first,moveY,map_sub,border_y,border_along,Polynomial.pow_comp]
  · rw [Polynomial.natDegree_comp,h.mark.degree,hl,mul_one]
  · exact h.monic.comp (Polynomial.monic_X_sub_C _) (by omega)
  · obtain ⟨w,hw⟩ := h.mark.marked
    refine ⟨w+G.eval 0,?_⟩
    rw [order_comp h.mark.ne (by simp [l]),show l = _ from rfl,Polynomial.eval_sub,
      Polynomial.eval_X,Polynomial.eval_C,add_sub_cancel_right,hw]
  · simpa [Polynomial.eval_comp,l] using h.mark.at_zero
  · exact (hp.slice_moveY G).trans h₁
  · rw [← hn] at hp h₁
    rw [hp.slice_moveY_next h₁,he,show b = _ from rfl,sub_self]
  · exact (hq.slice_moveY G).trans h₂

end Double
end J2
