module

public import J2.FourFive.Form
public import J2.Poles.Translate
public import J2.Poles.Unit
public import J2.Double.Input

/-! # The full column with masses 1, 4, 1 -/

@[expose] public section
noncomputable section
namespace J2
open Polynomial Residue

variable {K : Type*} [Field K] [CharZero K] {P Q R U V H : Plane K}
  {f : Polynomial K} {z J : K} {r s c k D γ : ℕ}

omit [CharZero K] in
/-- A bound for each translation coming from the remaining mass, independent of c. -/
theorem Shifts.height (h : Shifts r s c k P Q U V)
    (hp : Chart P Q r s D c k) (hd : D ≤ (γ+1)*k) {w : Weight} {E F : ℤ}
    (hw : ∀ n : ℕ, 0 < n → n ≤ γ → (n:ℤ)*w 0 ≤ w 1)
    (h₁ : Bound w P E) (h₂ : Bound w Q F) : Bound w U E ∧ Bound w V F := by
  suffices Chart U V r s D c k ∧ Bound w U E ∧ Bound w V F from this.2
  induction h with
  | refl => exact ⟨hp,h₁,h₂⟩
  | @push _ _ _ a t _ tie _ _ _ ih =>
    obtain ⟨d,e,u⟩ := ih.1.cut tie
    have hl : a ≤ γ := by
      by_contra! hh
      have : (γ+1)*k ≤ a*k := Nat.mul_le_mul_right k hh
      have := u.weight
      have := u.dp
      omega
    have hv := bound_shiftY (hw _ tie.ap hl) t
    exact ⟨ih.1.move tie.ap t,ih.2.1.subst (bound_x _ _) hv,ih.2.2.subst (bound_x _ _) hv⟩

namespace FourFive
variable [IsAlgClosed K]

structure Column (P Q : Plane K) (f : Polynomial K) (J : K) : Prop where
  left : Bound ordinary P 24
  right : Bound ordinary Q 30
  tie : Tie P Q 4 5 4 7 5
  monic : f.Monic
  degree : f.natDegree = 6
  heavy : f.rootMultiplicity 0 = 4
  lights : ∃ t w : K, t ≠ 0 ∧ w ≠ 0 ∧ t ≠ w ∧
    f.rootMultiplicity t = 1 ∧ f.rootMultiplicity w = 1
  first : border P = f^4
  second : border Q = f^5
  jn : J ≠ 0
  eqn : localJac 24 30 P Q = MvPolynomial.C J*x K^49

theorem column (h : Poles.Data 4 5 6 5 6 1 P Q R f J)
    (hz : f.rootMultiplicity 0 = 4)
    (hl : ∃ t w : K, t ≠ 0 ∧ w ≠ 0 ∧ t ≠ w ∧
      f.rootMultiplicity t = 1 ∧ f.rootMultiplicity w = 1) :
    ∃ U V, Column U V f J := by
  have hc := h.at_zero hz (by decide)
  obtain ⟨U,V,path,_,ht⟩ := hc.forced (a := 7) (b := 5) (by decide +kernel) (by decide) (by decide)
  obtain ⟨hp,hq⟩ := path.height hc (γ := 1) (by decide)
    (by intro n _ hn; rw [dir_zero,dir_one]; omega) h.table.first h.table.second
  rw [Nat.cast_one,show dir 1 1 = ordinary by funext i; simp [dir,ordinary]] at hp hq
  refine ⟨U,V,⟨?_,?_,ht,h.monic,h.degree,hz,hl,path.border_eq.1.trans h.first,
    path.border_eq.2.trans h.second,h.jn,path.keep h.equation⟩⟩
  · rw [mul_one] at hp; exact hp
  · rw [mul_one] at hq; exact hq

theorem input (h : Branch P Q H z 36 4 5 30 6 6 1 6 5 4) :
    ∃ U V : Plane K, ∃ f J, Column U V f J := by
  obtain ⟨U,V,W,f,j,g,hw,hz⟩ := Poles.input h (γ := 7) rfl rfl
  have h₀ : f.rootMultiplicity 0 = 1 := by obtain ⟨_,_⟩ := h.col_zero; omega
  obtain ⟨P',Q',R',u⟩ := g.unit (by decide) (by decide) (by omega) (by omega)
    (by intro i _ _; omega)
  let w := z^6
  have hn : w ≠ 0 := pow_ne_zero _ h.root_ne
  obtain ⟨t,ht,ht',he⟩ := Poles.three_roots g.monic g.degree h₀ hw hn
  classical
  have h₁ : f.rootMultiplicity t = 1 := by
    rw [he,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero w))
        (mul_ne_zero X_ne_zero (X_sub_C_ne_zero _))),
      rootMultiplicity_eq_zero (by simp [w,IsRoot,sub_ne_zero.mpr ht']),
      rootMultiplicity_mul (mul_ne_zero X_ne_zero (X_sub_C_ne_zero _)),
      rootMultiplicity_eq_zero (by simpa [IsRoot]),rootMultiplicity_X_sub_C,ite_eq_left rfl]
  have hh (a : K) : (f.comp (X+C w)).rootMultiplicity a = f.rootMultiplicity (a+w) := by
    rw [order_comp g.monic.ne_zero (by simp),eval_add,eval_X,eval_C]
  obtain ⟨A,B,hg⟩ := column (u.translate w) (by rw [hh,zero_add]; exact hw)
    ⟨-w,t-w,neg_ne_zero.mpr hn,sub_ne_zero.mpr ht',by intro hh; apply ht; linear_combination -hh,
      by rw [hh,neg_add_cancel,h₀],by rw [hh,sub_add_cancel,h₁]⟩
  exact ⟨_,_,_,_,hg⟩

end FourFive
end J2
