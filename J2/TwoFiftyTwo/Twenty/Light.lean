module

public import J2.TwoFiftyTwo.Twenty.Fold
public import J2.TwoTen.Ten.Form
public import J2.Moment.Three
public import J2.Moment.Free

/-! # The common depth-three translation at infinity -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo.Twenty
open Polynomial Residue Light
open TwoTen.Ten (Box back chart atZ rhs move)

variable {K : Type*} [Field K] {P Q U V R : Plane K} {E r : ℕ} {δ b z J B : K}
  {f L G : Polynomial K}

theorem light_origin {s : ℕ} (h : Box P E r δ) (hz : z ≠ 0) (he : (border P).natDegree = 2*E)
    (hp : border P = (X^20*(X+C z)^4)^s) (hr : s*4 = r) (B : K) :
    Starts (center (-z)⁻¹ (atZ E B (chart E δ P))) r := by
  have ho : (border P).rootMultiplicity (-z) = r := by
    have hn : X^20*(X+C z)^4 ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero)
      (pow_ne_zero _ (monic_X_add_C z).ne_zero)
    classical
    rw [hp,order_pow hn,rootMultiplicity_mul hn,rootMultiplicity_eq_zero (by simp [IsRoot,hz]),
      zero_add,← sub_neg_eq_add,← map_neg,order_pow (X_sub_C_ne_zero _),rootMultiplicity_X_sub_C,
      ite_eq_left rfl,mul_one,hr]
  have hn : border P ≠ 0 := hp.trans_ne (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ X_ne_zero)
    (pow_ne_zero _ (monic_X_add_C z).ne_zero)))
  apply row_center_starts
  · rw [h.light_border he,Ne,reverse_eq_zero]; exact hn
  · rw [h.light_border he,order_reverse _ (neg_ne_zero.mpr hz),ho]

def normalized (s : ℕ) (z : K) (P : Plane K) :=
  MvPolynomial.C ((z^4)⁻¹^s)*P

theorem shape (h : Box P E r δ) (s : ℕ) :
    Moment.Box (normalized s z (back r (chart E δ P))) r E :=
  ⟨(TwoTen.Ten.back_bound h.small).C_mul _,(reindex_y _ h.large).C_mul _⟩

theorem turn_eq (h : Box P E r δ) (s : ℕ) :
    Moment.turn r E (normalized s z (back r (chart E δ P))) =
      normalized s z (atZ E 0 (chart E δ P)) := by
  have hc : center (0:K) = AlgHom.id K (Plane K) := by ext i; fin_cases i <;> simp [center]
  simp only [Moment.turn,LinearMap.comp_apply,normalized,reindex_C_mul,atZ,hc,AlgHom.id_apply]
  have he := TwoTen.Ten.back_twice h.small
  unfold back at he ⊢
  rw [he]

theorem scale_deep {i j : ℕ} (hh : Deep i j (Moment.move G P)) (s : ℕ) (z : K) :
    Deep i j (Moment.move G (normalized s z P)) := by
  rw [normalized,map_mul,Moment.move,subst_C]
  exact (show Bound _ _ _ from hh).C_mul _

theorem infinity [CharZero K] [IsAlgClosed K] (h : Input P Q R z J) (hz : z ≠ 0)
    (hp : Box P 24 8 δ) (hq : Box Q 36 12 δ)
    (hj : jac (chart 24 δ P) (chart 36 δ Q) = -MvPolynomial.C (-J)*x K*(MvPolynomial.C δ+x K*y K)) :
    ∃ G, Deep 3 24 (Moment.move G (Moment.turn 8 24 (normalized 2 z (back 8 (chart 24 δ P))))) ∧
      Deep 3 36 (Moment.move G (Moment.turn 12 36 (normalized 3 z (back 12 (chart 36 δ Q))))) := by
  have ht := atZ_jac hp.large hq.large hj 0
  have hm := light_origin hp hz (by rw [h.first,natDegree_pow,h.degree]) h.first rfl 0
  obtain ⟨p,_,h₁,h₂⟩ := Light.unit_arc (E := 24) (F := 36) (c := 2) (a := 3)
    hm (by decide) rfl (by decide) ht (by simp [rhs,h.jn,hz]) (by decide +kernel)
  rw [turn_eq hp,turn_eq hq]
  refine ⟨-p,scale_deep ?_ _ _,scale_deep ?_ _ _⟩
  · simpa [Moment.move,moveY] using h₁
  · simpa [Moment.move,moveY] using h₂

end J2.TwoFiftyTwo.Twenty
