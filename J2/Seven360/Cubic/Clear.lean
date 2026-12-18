module

public import J2.Seven360.Cubic.Pair
public import J2.SevenPair.Clear

/-! # Both angular quotient tests without a horizontal bound -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

namespace Cubic

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W Z : Plane K} {z a J r ε : K} {f M A B D E : K[X]}
    {b i j k l m n d : ℕ} {s : Finset K}

variable {w : K} {L' : ℕ → K[X]}

variable {v c γ u o : ℕ} {G : Plane K}


open SevenPair TwoTwentyEight Moment

variable {D₀ E₀ A₀ B₀ : Plane K}

structure OpenRows (P Q A₀ B₀ : Plane K) : Prop where
  boxA : Bound (axis 0) A₀ 5
  boxB : Bound (axis 0) B₀ 8
  divA : x K^6 ∣ both K*P^2-Q*A₀
  divB : x K^9 ∣ both K*Q-P*B₀

omit [CharZero K] [IsAlgClosed K] in
theorem Twins.pos (h : Twins P Q f J n) : 0 < n := by
  have := order_le_degree f 0
  rw [h.leftRoot,h.degree] at this
  omega

omit [CharZero K] [IsAlgClosed K] in
theorem Twins.order (h : Twins P Q f J n) (e : EndPoint z ε) : f.rootMultiplicity z = 7 := by
  rcases e with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact h.leftRoot
  exact h.rightRoot

theorem Twins.tie (h : Twins P Q f J n) (e : EndPoint z ε) :
    Tie (center z P) (center z Q) 3 5 7 2 5 := by
  have ch := h.chart (h.order e) (by decide)
  obtain ⟨U,V,path,_,t⟩ := ch.forced (by decide +kernel) (by decide : Nat.Coprime 2 5) rfl
  obtain ⟨rfl,rfl⟩ := path.trivial ch (by decide)
  exact t

theorem Twins.quietA (h : Twins P Q f J n) (hn' : n ≤ 18) (m : Prepared Q R U V (5*n) 400) :
    Quiet R (U*(both K*P^2)) (5*n) 6 := by
  have hn := h.pos
  apply m.charts (r := 96) (by omega) (by omega) (by decide : 0 < 2)
    (by decide : 0 < 5) (show PowerSource Q (both K*P^2) 15 18 2 from
      ⟨P,9,2,dvd_mul_left _ _,rfl,h.source.swap⟩)
  intro z k hk ht
  rw [h.second,order_pow h.monic.ne_zero] at ht
  by_cases hd : ∃ ε, EndPoint z ε
  · obtain ⟨ε,e⟩ := hd
    left
    rw [h.order e] at ht
    subst k
    refine ⟨(h.tie e).second,?_,fun i hi => by omega⟩
    rw [map_mul,map_pow]
    exact ((both_bound e).mul ((h.tie e).first.pow 2)).mono (by decide)
  have hh := h.simple z (fun he => hd ⟨_,Or.inl ⟨he,rfl⟩⟩) (fun he => hd ⟨_,Or.inr ⟨he,rfl⟩⟩)
  rw [show k = 5 by omega]
  exact .inr ⟨by decide,fun i hi => by omega⟩

theorem Twins.quietB (h : Twins P Q f J n) (hn' : n ≤ 18) (m : Prepared P R U V (3*n) 400) :
    Quiet R (U*(both K*Q)) (3*n) 9 := by
  have hn := h.pos
  apply m.charts (r := 82) (by omega) (by omega) (by decide : 0 < 2)
    (by decide : 0 < 5) (h.source.multiple _)
  intro z k hk ht
  rw [h.first,order_pow h.monic.ne_zero] at ht
  by_cases hd : ∃ ε, EndPoint z ε
  · obtain ⟨ε,e⟩ := hd
    left
    rw [h.order e] at ht
    subst k
    refine ⟨(h.tie e).first,?_,fun i hi => by omega⟩
    rw [map_mul]
    exact ((both_bound e).mul (h.tie e).second).mono (by decide)
  have hh := h.simple z (fun he => hd ⟨_,Or.inl ⟨he,rfl⟩⟩) (fun he => hd ⟨_,Or.inr ⟨he,rfl⟩⟩)
  rw [show k = 3 by omega]
  exact .inr ⟨by decide,fun i hi => by omega⟩


theorem Twins.clear (h : Twins P Q f J n) (hn' : n ≤ 18) :
    ∃ A₀ B₀, OpenRows P Q A₀ B₀ := by
  have hn := h.pos
  obtain ⟨_,_,_,m⟩ := preparation (P := Q) (show (border Q).Monic by rw [h.second]; exact h.monic.pow _)
    (show (border Q).natDegree = 5*n by rw [h.second,natDegree_pow,h.degree])
    (by omega) (by decide : 0 < 400)
  obtain ⟨_,_,_,t⟩ := preparation (P := P) (show (border P).Monic by rw [h.first]; exact h.monic.pow _)
    (show (border P).natDegree = 3*n by rw [h.first,natDegree_pow,h.degree])
    (by omega) (by decide : 0 < 400)
  obtain ⟨A,ha,ha'⟩ := m.clear (by omega) (by decide) (h.quietA hn' m)
  obtain ⟨B,hb,hb'⟩ := t.clear (by omega) (by decide) (h.quietB hn' t)
  exact ⟨A,B,ha,hb,ha',hb'⟩

theorem OpenRows.local_bounds (c : OpenRows P Q A₀ B₀) (h : Twins P Q f J n) (e : EndPoint z ε) :
    Bound (inward 2 5) (center z A₀) (-26) ∧ Bound (inward 2 5) (center z B₀) (-40) := by
  have hp : (border (center z P)).coeff 21 ≠ 0 := by
    apply OneSixtyFive.Seven.first_coeff _ (by
      rw [border_center,h.first,pow_comp]
      exact pow_ne_zero _ (mt comp_X_add_C_eq_zero_iff.mp h.monic.ne_zero))
    rw [border_center,h.first,order_comp (pow_ne_zero _ h.monic.ne_zero) (by simp),
      order_pow h.monic.ne_zero,eval_add,eval_X,eval_C,zero_add,h.order e]
  have hq : (border (center z Q)).coeff 35 ≠ 0 := by
    apply OneSixtyFive.Seven.first_coeff _ (by
      rw [border_center,h.second,pow_comp]
      exact pow_ne_zero _ (mt comp_X_add_C_eq_zero_iff.mp h.monic.ne_zero))
    rw [border_center,h.second,order_comp (pow_ne_zero _ h.monic.ne_zero) (by simp),
      order_pow h.monic.ne_zero,eval_add,eval_X,eval_C,zero_add,h.order e]
  have h₁ := map_dvd (center z) c.divA
  have h₂ := map_dvd (center z) c.divB
  simp only [map_pow,show center z (x K) = x K from subst_x ..,map_sub,map_mul] at h₁ h₂
  have t := h.tie e
  exact ⟨Moment.bound (N := 6) t.second ((both_bound e).mul (t.first.pow 2))
      (by rw [wt_inward,idx_left,idx_right]; decide) hq (Eightfold.center_bound c.boxA z) h₁,
    Moment.bound (N := 9) t.first ((both_bound e).mul t.second)
      (by rw [wt_inward,idx_left,idx_right]; decide) hp (Eightfold.center_bound c.boxB z) h₂⟩


end Cubic

end J2.Seven360
