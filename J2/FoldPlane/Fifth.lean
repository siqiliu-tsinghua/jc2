module

public import J2.FoldPlane.Integral

/-! # The surviving divisibility condition in the fifth row -/

@[expose] public section
noncomputable section
namespace J2.FoldPlane
open MvPolynomial Residue Fold

open Good IsLocalRing

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {P Q A B T : Plane K} {H : Polynomial K}
    {P' Q' A' B' T' : Plane (ResidueField O)} {H' : Polynomial (ResidueField O)}
    {n i : ℕ}


theorem positive_square (h : ∀ i, 0 < i → coeffX P i = 0) (hi : 0 < i) :
    coeffX (P^2) i = 0 := by
  rw [sq,coeffX_mul]
  apply Finset.sum_eq_zero
  intro k _
  cases k with
  | zero => rw [Nat.sub_zero,h _ hi,mul_zero]
  | succ k => rw [h _ (Nat.succ_pos _),zero_mul]

theorem Contact.fifth [IsAlgClosed K] {S D : Polynomial (ResidueField O)} (h : Contact P Q H)
    (h₂ : (2:Polynomial (ResidueField O)) ≠ 0)
    (hh : RedPoly O H H') (hn : H' ≠ 0)
    (hp : ∀ i, 0 < i → i < 5 → RedPoly O (coeffX P i) 0)
    (hp₅ : RedPoly O (coeffX P 5) S)
    (hq : ∀ i, i < 3 → Present O (coeffX Q i))
    (hd : RedPoly O (border Q) D) :
    ∃ M, D = H'^2*M ∧ H' ∣ 8*(Polynomial.X^6*M)^2*Polynomial.derivative H'^2*S := by
  obtain ⟨A,B,M,R,c,hc,rfl,ha,hb,hm,hu,hw,he⟩ := h.truncate
  have hs : Agree 3 P (A^2) := (hu.weaken (by decide : 3 ≤ 6)).trans
    (show Agree 3 (A^2+x K^3*B) (A^2) by rw [Agree,add_sub_cancel_left]; exact dvd_mul_right ..)
  obtain ⟨A',hr,hh',hz⟩ := red_root hs ha h₂ hh hn (fun i hi hj => hp i hi (by omega))
  have hv : ∀ i, i < 3 → ∀ F, RedPoly O (coeffX P (3+i)) F → RedPoly O (coeffX B i) F := by
    intro i hi F hf
    have h₀ := coeffX_eq hu (show 3+i < 6 by omega)
    rw [coeffX_add,coeffX_pad] at h₀
    have h₁ := hf.sub (red_x (hr.pow 2) (3+i))
    rwa [h₀,add_sub_cancel_left,positive_square hz (by omega),sub_zero] at h₁
  have hv₀ : ∀ i, i < 2 → RedPoly O (coeffX B i) 0 :=
    fun i hi => hv i (by omega) _ (hp _ (by omega) (by omega))
  obtain ⟨B',hg⟩ := red_low O hb (fun i hi => by
    by_cases hk : i < 2
    · exact ⟨_,hv₀ i hk⟩
    have : i = 2 := by omega
    subst i
    exact ⟨_,hv 2 (by decide) _ hp₅⟩)
  have hb' := red_zero_rows hv₀ hg
  have hs' := (red_x hg 2).eq (hv 2 (by decide) _ hp₅) rfl
  obtain ⟨M',hm'⟩ := red_low O hm (red_quotient (hr.pow 2)
    (by rw [map_pow,hh']; exact pow_ne_zero 2 hn) hw hq)
  refine ⟨border M',?_,?_⟩
  · have h₀ := coeffX_eq hw (by decide : 0 < 3)
    rw [coeffX_zero,coeffX_zero,map_mul,map_pow] at h₀
    exact hd.eq ((hh.pow 2).mul (red_head hm')) h₀
  have ht := hh.dvd_of_ne (red_head (red_test hr (((red_y O).pow 6).mul hm') hg)) hn
    (tangent hc he)
  rwa [test_at_double hb',map_mul,map_pow,border_y,hh',hs'] at ht

end J2.FoldPlane
