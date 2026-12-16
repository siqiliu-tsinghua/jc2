module

public import J2.FoldPlane.Tangent

/-! # Transporting contact with a square to a normalized representative -/

@[expose] public section
noncomputable section
namespace J2.FoldPlane
open MvPolynomial Residue Fold

variable {K : Type*} [Field K] {P Q R U V W : Plane K} {J b z : K}
    {i j k m n r s a d : ℕ}
variable {H : Polynomial K} {A B D E M N : Plane K}
variable {T Z : Plane K} {c t u v : K}

/-- Contact with a square on the first six rows, including the
    amplitude relation along the square root. -/
def Contact (P W : Plane K) (H : Polynomial K) :=
  ∃ (A B M R : Plane K) (c : K), c ≠ 0 ∧ border A = H ∧ Bound (axis 0) A 2 ∧
    Agree 6 P (A^2+x K^3*B) ∧ Agree 3 W (A^2*M) ∧
    Agree 3 (B^2) (C c*(y K^6*M)+A*R)

variable [CharZero K]

theorem Shift.contact (h : Shift P Q W A M (x K^6*N) U V E z J)
    (hj : J ≠ 0) (hl : Expansion P Q W A B N J)
    (ht : Bound (axis 0) A 2) (hw : Agree 3 W (A^2*M))
    (he : Agree 3 (4*C J*y K^6*M) (4*A*N-3*B^2)) : Contact U E (border A) := by
  let L := 2*C z*x K*y K^4
  let c := -4*J/3
  let R := C (4/3:K)*N+2*B*L+A*L^2
  refine ⟨A,B+A*L,M,R,c,by simp [c,hj],rfl,ht,?_,?_,?_⟩
  · refine (h.first_low.weaken (by decide)).trans (Agree.of_eq ?_)
    rw [hl.first,step,diag]
    unfold L
    ring
  · obtain ⟨t,hh⟩ := h.companion
    refine Agree.trans ?_ hw
    rw [hh,Agree,add_right_comm _ _ (launch 6 t V),add_assoc,add_sub_cancel_left]
    exact dvd_add ((pow_dvd_pow _ (by decide : 3 ≤ 6)).trans (launch_dvd _ _ _))
      (dvd_mul_of_dvd_left ((pow_dvd_pow _ (by decide : 3 ≤ 4)).trans (step_dvd _)) _)
  have h₁ : (3:Plane K)*C c = -4*C J := by
    rw [← map_ofNat (C : K →+* Plane K) 3,← map_mul,show 3*c = -4*J by unfold c; ring,
      map_mul,map_neg,map_ofNat]
  have h₂ : (3:Plane K)*C (4/3:K) = 4 := by
    rw [← map_ofNat (C : K →+* Plane K) 3,← map_mul,show 3*(4/3:K) = 4 by ring,map_ofNat]
  apply Agree.cancel_left (R := 3) _ (by rw [map_ofNat]; norm_num)
  unfold Agree at he ⊢
  convert he using 1
  unfold R
  linear_combination -y K^6*M*h₁-A*N*h₂

omit [CharZero K] in
theorem Contact.truncate (h : Contact P W H) :
    ∃ (A B M R : Plane K) (c : K), c ≠ 0 ∧ border A = H ∧ Bound (axis 0) A 2 ∧
      Bound (axis 0) B 2 ∧ Bound (axis 0) M 2 ∧
      Agree 6 P (A^2+x K^3*B) ∧ Agree 3 W (A^2*M) ∧
      Agree 3 (B^2) (C c*(y K^6*M)+A*R) := by
  obtain ⟨A,B,M,R,c,hc,h₀,ha,hp,hw,he⟩ := h
  obtain ⟨B',D,hb,hb'⟩ := cut_x B 3
  obtain ⟨M',G,hm,hm'⟩ := cut_x M 3
  have hu : Agree 3 B B' := ⟨D,by rw [hb,add_sub_cancel_left]⟩
  have hv : Agree 3 M M' := ⟨G,by rw [hm,add_sub_cancel_left]⟩
  exact ⟨A,B',M',R,c,hc,h₀,ha,hb',hm',
    hp.trans ((Agree.refl _).add (hu.raise (dvd_refl _))),
    hw.trans ((Agree.refl _).mul hv),
    ((hu.symm.pow 2).trans he).trans
      (((Agree.refl _).mul ((Agree.refl _).mul hv)).add (.refl _))⟩

end J2.FoldPlane
