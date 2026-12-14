module

public import J2.TwoTwentyEight.Pole
public import J2.GD.Jet.Quotient

/-! # The first two physical rows and the congruence at the light roots -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyEight
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R H : Plane K}
    {f g : Polynomial K} {J z : K} {M T : Polynomial K} {Z : Plane K} {ε : K} {i k l : ℕ} {D E : Polynomial K}

theorem Sevens.early {B : Plane K} {u : Polynomial K} (h : Sevens P Q f J)
    (b : Moment.Model P B u 32 100) : Moment.Quiet B (along u*Q) 32 4 := by
  have hs : PowerSource P Q 8 12 3 := by simpa using h.source.multiple 1
  apply b.charts (r := 21) (by decide) (by decide) (by decide : 0 < 1)
    (by decide : 0 < 2) hs
  intro z k hk ht
  rw [h.first,order_pow h.monic.ne_zero] at ht
  by_cases hd : ∃ ε, EndPoint z ε
  · obtain ⟨ε,e⟩ := hd
    left
    rw [e.order h] at ht
    subst k
    exact ⟨(h.tie e).first,(h.tie e).second,fun i hi => by omega⟩
  have hh := h.simple z (fun he => hd ⟨_,Or.inl ⟨he,rfl⟩⟩)
    (fun he => hd ⟨_,Or.inr ⟨he,rfl⟩⟩)
  rw [show k = 2 by omega]
  right
  exact ⟨by decide,fun i hi => by omega⟩

theorem Sevens.square (h : Sevens P Q f J) :
    ∃ Z, border Z = f ∧ x K^4 ∣ P-Z^2 ∧
      ∀ z ε : K, EndPoint z ε → Bound (inward 1 2) (center z Z) (-7) := by
  obtain ⟨B,u,b⟩ := Moment.model h.hp h.top 100
  obtain ⟨Z,_,hx,hc⟩ := b.clear (by decide) (by decide : 4 ≤ 100) h.hq (h.early b)
  obtain ⟨hz,hs⟩ := GD.quotient_square (by decide : 0 < 4) (by decide : 0 < 4)
    h.monic.ne_zero (by rw [h.degree]; decide) h.first h.second (z := 0)
    (show x K^4 ∣ localJac 8 12 P Q by
      rw [show localJac 8 12 P Q = MvPolynomial.C J*x K^17 from h.equation]
      exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by decide)) _) hc
    (by intro i hi hi' k; rw [h.leftRoot]; omega)
  refine ⟨Z,hz,hs,?_⟩
  intro z ε e
  have hn : (border (center z P)).coeff 14 ≠ 0 := by
    obtain ⟨M,hm⟩ := h.factor
    rw [border_coeff]
    change entry (center z P) 0 (7*2) ≠ 0
    rw [e.lead hm h.first]
    apply pow_ne_zero
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simpa using hm.left
    simpa using hm.right
  have hw := map_dvd (center z) hc
  rw [map_pow,show center z (x K) = x K from subst_x ..,map_sub,map_mul] at hw
  exact Moment.bound (N := 4) (h.tie e).first (h.tie e).second
    (by rw [wt_inward,idx_left,idx_right]; decide) hn (Eightfold.center_bound hx z) hw

structure Rows (P : Plane K) (M D E : Polynomial K) : Prop where
  first : coeffX P 1 = span K^12*M*D
  second : coeffX P 2 = span K^10*E
  light : M ∣ 4*E-D^2

theorem Sevens.rows (h : Sevens P Q f J) (hm : Mother f M) :
    ∃ D E, Rows P M D E := by
  obtain ⟨Z,hz,hs,hw⟩ := h.square
  obtain ⟨B,hB⟩ := ends_dvd (k := 7) hw (i := 1) (l := 5) (by decide)
  obtain ⟨C,hC⟩ := ends_dvd (k := 7) hw (i := 2) (l := 3) (by decide)
  have hp := coeffX_eq hs (by decide : 1 < 4)
  have hq := coeffX_eq hs (by decide : 2 < 4)
  simp only [sq,coeffX_mul,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    Nat.reduceSub,coeffX_zero,hz,hm.factor,hB,hC] at hp hq
  refine ⟨2*B,B^2+2*M*C,?_,?_,⟨8*C,?_⟩⟩
  · rw [hp]; ring
  · rw [hq]; ring
  ring

end J2.TwoTwentyEight
