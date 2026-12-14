module

public import J2.GD.Light
public import J2.GD.Flux.Apply

/-! # First-order control at every light root -/

@[expose] public section
noncomputable section
namespace J2.GD
open Polynomial Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q : Plane K} {k E F c : ℕ} {J z : K}

/-- A fractional first separation before the ordinary blow-up would
give a positive clock of degree at most one and hence an integral slope. -/
theorem light_ordinary (hp : Starts P k) (hk : 0 < k) (hc : 0 < c)
    (hl : c*k < E) (hj : localJac E F P Q = MvPolynomial.C J*x K^(E+F-c))
    (hn : J ≠ 0) : Bound (inward 1 1) P (-((1:ℤ)*k)) := by
  obtain ⟨a,b,ha,hb,_,hw,hs⟩ := slope hp hk hk
  rcases le_or_gt b a with hba | hab
  · exact weaken (u := 1) (v := 1) hw hb (by simpa)
  have cut := Nat.mul_lt_mul_of_pos_right hab hk
  have hlt := cut.trans_le (Nat.mul_le_mul_left b ((Nat.le_mul_of_pos_left k hc).trans hl.le))
  obtain ⟨hco,hwide⟩ := hs cut
  have hf : Split P P (front P k a b) 1 1 k a b := by
    refine ⟨hwide.ne,homogeneous_face _ _ _,hwide,hp.front_height ha b,1,1,
      one_ne_zero,one_ne_zero,?_⟩
    simp
  have ht : lightTestBefore E c k k = false := by
    by_contra! hn'
    simp only [Bool.not_eq_false,lightTestBefore,List.any_eq_true,Bool.and_eq_true,
      decide_eq_true_eq] at hn'
    obtain ⟨d,_,i,_,⟨_,hi,hik,_⟩,_⟩ := hn'
    exact hik.not_ge (Nat.mul_le_mul_right k ((Nat.le_mul_of_pos_right d hc).trans hi.le))
  obtain ⟨z,hz⟩ := unit_full hf hp hw hk ha hb hco hlt hl
    (hj.trans (mul_comm _ _)) (by simpa) cut ht
  have := hf.integer hb hco hk hz
  omega

theorem light_first (hp : border P ≠ 0) (hc : 0 < c)
    (hl : c*(border P).rootMultiplicity z < E)
    (hj : localJac E F P Q = MvPolynomial.C J*x K^(E+F-c)) (hn : J ≠ 0) :
    (X-C z)^(border P).rootMultiplicity z ∣ (X-C z)*coeffX P 1 := by
  by_cases hk : 0 < (border P).rootMultiplicity z
  · have hs : Starts (center z P) ((border P).rootMultiplicity z) := by
      constructor
      · rw [border_center]
        exact mt (comp_X_add_C_eq_zero_iff (t := z)).mp hp
      rw [border_center,rootMultiplicity_eq_natTrailingDegree]
    have hh := light_ordinary hs hk hc hl (Q := center z Q)
      (F := F) (by rw [center,localJac_subst_y,hj]; simp [J2.y]) hn
    obtain ⟨R,hR⟩ := order_one (by decide : 1 < 2*1) hh
    refine ⟨R.comp (X-C z),?_⟩
    have hw := congrArg (fun g : K[X] => g.comp (X-C z)) hR
    rw [center_first,mul_comp,X_comp,comp_assoc,add_comp,X_comp,C_comp,sub_add_cancel,
      comp_X,mul_comp,pow_comp,X_comp] at hw
    exact hw
  simp [show (border P).rootMultiplicity z = 0 by omega]

end J2.GD
