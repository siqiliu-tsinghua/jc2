module

public import J2.TwinFour.Arc

/-! # Comparing the two leading signs in a cleared square identity -/

@[expose] public section
noncomputable section
namespace J2.TwinFour
open Polynomial Residue TwoRoots

variable {K : Type*} [Field K] {P Q H T U V W R A B L M N : Plane K}
    {z w α β a b s t u v c d e l p q r J : K} {f g h F G D : K[X]} {i j k m n : ℕ}
variable {α₁ α₂ β₁ β₂ γ : RatPlane K} {σ τ : Plane K →+* RatPlane K}
    {Z E D₀ S : Plane K}

def value (Z H : Plane K) := (subst Z H).comp vertical

theorem Pole.value (hc : σ.comp MvPolynomial.C = base K)
    (hh : Pole 1 (σ H) h) (hd : f.natDegree ≤ n) (Z : Plane K) :
    Pole n (σ (value Z H f)) (h^n*C (f.coeff n)) := by
  have hh' : Bound (axis 1) (vertical f) n := by
    apply horizontal_bound
    intro j hj
    rw [slice_vertical,coeff_eq_zero_of_natDegree_lt (by omega),map_zero]
  have he := hh.specialize (regular (0:Plane K)) (Atlas.swap_bound.mpr hh')
  rw [Atlas.swapped,slice_vertical,C_comp,Atlas.swap,at_subst,at_x,at_y,map_zero] at he
  have hi : ∀ U V : RatPlane K, atPair (base K) U (σ H) (vertical f) =
      atPair (base K) V (σ H) (vertical f) := by
    intro U V
    clear hd hh' he
    induction f using Polynomial.induction_on' with
    | add p q ip iq => rw [map_add,map_add,map_add,ip,iq]
    | monomial i c => simp [← C_mul_X_pow_eq_monomial]
  rw [TwinFour.value,AlgHom.comp_apply,map_subst,hc,hi (σ Z) 0]
  exact he

def obstruction (Z H R : Plane K) (f g : K[X]) :=
  (value Z H f+R*value Z H g)*R^2

theorem project_obstruction (hc : σ.comp MvPolynomial.C = base K)
    (hn : h ≠ 0) (hh : Pole 1 (σ H) h) (hr : Pole 1 (σ R) (C c*h)) (hcn : c ≠ 0)
    (hd : f.natDegree ≤ n+1) (hg : g.natDegree ≤ n)
    (he : Pole (n+1+2) (σ (obstruction Z H R f g)) 0) :
    f.coeff (n+1)+c*g.coeff n = 0 := by
  have h₀ := hh.value hc hd Z
  have h₁ := hr.mul (hh.value hc hg Z)
  rw [add_comm 1 n] at h₁
  rw [obstruction,map_mul,map_add,map_mul,map_pow] at he
  have hx := ((h₀.add h₁).mul (hr.pow 2)).unique he
  have hv := (mul_eq_zero.mp hx).resolve_right (pow_ne_zero _
    (mul_ne_zero (C_ne_zero.mpr hcn) hn))
  apply C_eq_zero.mp
  apply mul_left_cancel₀ (pow_ne_zero (n+1) hn)
  rw [map_add C,map_mul C]
  rw [pow_succ h] at hv ⊢
  linear_combination hv

structure Signs (σ τ : Plane K →+* RatPlane K) (H R : Plane K) : Prop where
  left : σ.comp MvPolynomial.C = base K
  right : τ.comp MvPolynomial.C = base K
  pos : ∃ h, h ≠ 0 ∧ Pole 1 (σ H) h ∧ Pole 1 (σ R) h
  neg : ∃ h, h ≠ 0 ∧ Pole 1 (τ H) h ∧ Pole 1 (τ R) (-h)

theorem Signs.estimate [CharZero K] (s : Signs σ τ H R) (hk : 0 < k)
    (hl : Limited (k+2) (σ (obstruction Z H R f g)))
    (hr : Limited (k+2) (τ (obstruction Z H R f g))) :
    f.natDegree ≤ k ∧ g.natDegree < k := by
  obtain ⟨u,hu,h₀,h₁⟩ := s.pos
  obtain ⟨v,hv,h₂,h₃⟩ := s.neg
  let n := max (f.natDegree-1) g.natDegree
  by_contra hn
  have ht : k ≤ n := by unfold n;omega
  have ha : f.natDegree ≤ n+1 := by unfold n; omega
  have hb : g.natDegree ≤ n := by unfold n; omega
  have he := project_obstruction (c := 1) s.left hu h₀ (by rw [map_one,one_mul];exact h₁)
    one_ne_zero ha hb (hl.grow (by omega))
  have hf := project_obstruction (c := -1) s.right hv h₂ (by rw [map_neg,map_one,neg_one_mul];exact h₃)
    (neg_ne_zero.mpr one_ne_zero) ha hb (hr.grow (by omega))
  have hfa : f.coeff (n+1) = 0 := by
    apply mul_left_cancel₀ (show (2:K) ≠ 0 by norm_num)
    linear_combination he+hf
  have hgb : g.coeff n = 0 := by
    apply mul_left_cancel₀ (show (2:K) ≠ 0 by norm_num)
    linear_combination he-hf
  have aux (p : K[X]) (i : ℕ) (hi : 0 < i) (hd : p.natDegree ≤ i) (he : p.coeff i = 0) :
      p.natDegree < i := by
    rcases hd.eq_or_lt with h|h
    · rw [← h,coeff_natDegree,leadingCoeff_eq_zero] at he
      rw [he,natDegree_zero]
      exact hi
    exact h
  have ha' := aux f _ (by omega) ha hfa
  have hb' := aux g _ (by omega) hb hgb
  unfold n at *
  omega

end J2.TwinFour
