module

public import J2.Twenty345.Variation.Divide

/-! # There is only one possible nonconstant variation -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Variation
open Polynomial GD Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J u v a b c z : K} {f A B F G L H : K[X]}
    {T : ℕ → Plane K} {s : Finset K} {m : K → ℕ}
open Poles Minors
open ClockReduction TwoFiftyFive.Triple

omit [IsAlgClosed K] in
theorem match_mode (hf : f.natDegree = 20) (hd : H.natDegree = 12)
    (he : (theta 3 5 f B).natDegree ≤ 20) (hh : (theta 3 5 f H).natDegree ≤ 20) :
    ∃ a b : K, B = C a+C b*H := by
  have price (p : K[X]) (hp : (theta 3 5 f p).natDegree ≤ 20) :
      p.natDegree = 0 ∨ p.natDegree = 12 := by
    by_cases hl : p.natDegree = 12
    · exact .inr hl
    left
    by_contra hn
    have h₁ := ne_zero_of_natDegree_gt (by omega : 0 < f.natDegree)
    have h₂ := ne_zero_of_natDegree_gt (by omega : 0 < p.natDegree)
    have := (theta_degree (m := 3) (n := 5) h₁ h₂ (by rw [hf];omega)).2
    omega
  let b := B.coeff 12 / H.leadingCoeff
  let L := B-C b*H
  have hB : B.natDegree ≤ 12 := by have := price B he;omega
  have hH := ne_zero_of_natDegree_gt (by omega : 0 < H.natDegree)
  have hl : L.natDegree < 12 := by
    refine GD.degree_drop ((natDegree_sub_le ..).trans
      (max_le hB ((natDegree_C_mul_le ..).trans hd.le))) ?_ (by decide)
    unfold L b
    rw [coeff_sub,coeff_C_mul,← hd,coeff_natDegree,sub_eq_zero,
      div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hH)]
  have hc := price L (by
    unfold L
    rw [theta_sub,theta_scale]
    exact (natDegree_sub_le ..).trans (max_le he ((natDegree_C_mul_le ..).trans hh)))
  exact ⟨_,b,sub_eq_iff_eq_add.mp (eq_C_of_natDegree_eq_zero (hc.resolve_right hl.ne))⟩

omit [IsAlgClosed K] in
theorem mode (h : Input P Q R f J) (g : Link f s m u c A L v)
    (hp : 5*coeffX P 1 = 2*f*(5*f*derivative B-3*derivative f*B)) :
    let q := part s id m
    ∃ a b : K, B = C a+C b*high (q 3) (q 1) (q 0) := by
  have hl : (coeffX P 1).natDegree ≤ 39 := upper_below h.table.monic (by decide)
    (by decide : 0 < 1)
  have hr : 2*f*theta 3 5 f B = -(X*(5*coeffX P 1)) := by
    rw [theta_eq,hp];norm_num;ring
  have hn : (2:K[X])*f ≠ 0 := mul_ne_zero (by norm_num) h.monic.ne_zero
  obtain ⟨hd,hh⟩ := exceptional g
  apply match_mode h.degree hd _ hh
  by_cases ht : theta 3 5 f B = 0
  · rw [ht,natDegree_zero]; decide
  have hb : (2*f*theta 3 5 f B).natDegree ≤ 40 := by
    rw [hr,natDegree_neg]
    exact natDegree_mul_le.trans ((Nat.add_le_add natDegree_X.le
      (natDegree_mul_le.trans (Nat.add_le_add (by simp : (5:K[X]).natDegree ≤ 0)
        hl))).trans (by decide))
  rw [natDegree_mul hn ht,natDegree_mul (by norm_num) h.monic.ne_zero,h.degree] at hb
  omega

end J2.Twenty345.Variation
