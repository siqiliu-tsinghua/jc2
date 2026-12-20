module

public import J2.ThreeNinetyOne.Eleven.Support
public import J2.Five357.Source

/-! # Simultaneous quadratic inversion in both late charts -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open MvPolynomial Residue Five357 TwoTen.Ten

variable {K : Type*} [Field K] [CharZero K]
    {P Q R A B : Plane K} {J β δ z : K} {r E : ℕ}

omit [CharZero K] in
theorem pull_size (h : Pull E δ P A) (p : Box P E r δ) (hr : r ≤ 2*E) :
    Bound (dir 0 1) A r ∧ Bound (dir 1 1) A (↑E+↑(r/2:ℕ)) := by
  have ht (d : Exponent) (hd : d ∈ (invert 1 (2*E) P).support) :
      2*(d 0:ℤ)+d 1 ≤ 2*E+r ∧ (d 0:ℤ) ≤ ↑E+↑(r/2:ℕ) := by
    obtain ⟨m,he,rfl⟩ := reindex_hit hd
    have hi := p.inner _ he
    have hd := p.degree _ he
    rw [wt_inward] at hi
    rw [wt_dir] at hd
    rw [idx_left,idx_right,wt_dir]
    omega
  constructor
  · have hs : Bound (dir 2 1) (invert 1 (2*E) P) (2*E+(r:ℤ)) := by
      intro d hd
      rw [wt_dir]
      simpa [mul_comm] using (ht d hd).1
    exact (h.transfer (a:=0) (b:=1) (by decide) hs).mono (by omega)
  have hs : Bound (dir 1 0) (invert 1 (2*E) P) (↑E+↑(r/2:ℕ)) := by
    intro d hd
    rw [wt_dir]
    simpa using (ht d hd).2
  exact (h.transfer (a:=1) (b:=0) (by decide) hs).mono (by omega)

omit [CharZero K] in
theorem pull_equation (p : Box P 24 4 δ) (q : Box Q 30 5 δ)
    (hp : Pull 24 δ P A) (hq : Pull 30 δ Q B)
    (hj : localJac 24 30 P Q = C J*x K^49) :
    localJac 24 30 A B = C (-J)*x K^49*quad δ^4 := by
  have hi : localJac 24 30 (invert 1 48 P) (invert 1 60 Q) = C (-J)*x K^58 := by
    have hw : dir 1 1 = inward (-1) (-1) := by funext i; simp [inward]
    have h₁ : Bound (dir 1 1) P 48 := p.degree
    have h₂ : Bound (dir 1 1) Q 60 := q.degree
    rw [hw] at h₁ h₂
    have ht := inward_source h₁ h₂ hj
    rw [← hw,Int.cast_neg,Int.cast_one,neg_one_mul J] at ht
    exact ht
  simpa only [Nat.cast_ofNat] using hp.scaled hq (m:=49) (n:=4) rfl hi

omit [CharZero K] in
theorem move_size (h : Pull E δ P A) (p : Box P E r δ) (hr : r ≤ 2*E) (z : K) :
    Bound (dir 0 1) (move z A) r ∧ Bound (dir 1 1) (move z A) (↑E+↑(r/2:ℕ)) := by
  obtain ⟨h₁,h₂⟩ := pull_size h p hr
  exact ⟨h₁.subst (bound_x _ _) (bound_shiftY (by decide) z),moved h₂ z⟩

theorem move_quad (δ : K) : move (δ/2) (quad δ) = y K^2-C ((δ/2)^2)*x K^2 := by
  have he : C δ = 2*(C (δ/2) : Plane K) := by
    rw [← map_ofNat C 2,← map_mul]; congr 1; ring
  simp only [move,quad,shiftY,map_mul,map_sub,subst_x,subst_y,subst_C,map_pow,pow_one,he,map_ofNat]
  ring

theorem move_equation (hj : localJac 24 30 A B = C (-J)*x K^49*quad δ^4) :
    localJac 24 30 (move (δ/2) A) (move (δ/2) B) =
      C (-J)*x K^49*(y K^2-C ((δ/2)^2)*x K^2)^4 := by
  have hp : pderiv 1 (shiftY 1 (δ/2)) = 1 := by simp [shiftY,x,y]
  have hm := move_quad δ
  unfold move at hm ⊢
  rw [localJac_subst_y,hj,hp,mul_one,map_mul,map_pow,hm,map_mul,map_pow,
      subst_x,subst_C]

end J2.ThreeNinetyOne.Eleven
