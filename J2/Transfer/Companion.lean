module

public import J2.Residue.Weight
public import J2.Transfer.Regular

/-! # Transferring a terminal support bound to the companion polynomial -/

@[expose] public section
noncomputable section
namespace J2

open Polynomial
variable {K : Type*} [Field K] {P Q : Plane K} {E F k : ℕ} {c l : ℤ}

/-- Find the first zero-height row, including the case where the final
supporting line used in the bound touches only the horizontal axis. -/
theorem Starts.terminal (h : Starts P k) (hl : 0 < l) (he : 0 < E)
    (hp : Bound (inward l 1) P (-(E:ℤ))) :
    ∃ a b : ℤ, ∃ p : Polynomial K, 0 < a ∧ 0 < b ∧ a ≤ b*l ∧
      Layer a b E P 0 p ∧ 0 < p.natDegree := by
  suffices ∃ a b : ℤ, 0 < a ∧ 0 < b ∧ a ≤ b*l ∧
      Bound (inward a b) P (-(b*E)) ∧
      ∃ m ∈ (face (inward a b) (-(b*E)) P).support, 0 < m 1 by
    obtain ⟨a,b,ha,hb,h₁,h₂,m,hm,hm'⟩ := this
    obtain ⟨hm,hw⟩ := mem_face_iff.mp hm
    have ht := top_of_mem h₂ hm hw
    exact ⟨a,b,faceCol _ _ _,ha,hb,h₁,⟨by rw [zero_sub]; exact ht,by rw [zero_sub]; rfl⟩,
      hm'.trans_le (ht.faceCol_order (neg_ne_zero.mpr hb.ne') hm hw)⟩
  by_cases hs : Bound (inward 0 1) (face (inward l 1) (-(E:ℤ)) P) (-(E:ℤ))
  · have hn : ¬Bound (inward 0 1) P (-(E:ℤ)) := by
      intro hb
      have := hb _ h.mem
      simp only [wt_inward,idx_left,idx_right] at this
      omega
    obtain ⟨u,t,hu,ht,hb,m,hm,hv⟩ := hp.next hs hn
    have hw : blend (inward l 1) (inward 0 1) u t = inward (u*l) (u+t) := by
      ext i; fin_cases i <;> simp [blend]
      ring
    have hh : u*(-(E:ℤ))+t*(-(E:ℤ)) = -((u+t)*E) := by ring
    rw [hw,hh] at hb hm
    refine ⟨u*l,u+t,mul_pos hu hl,add_pos hu ht,(by
      linear_combination mul_nonneg ht.le hl.le),hb,m,hm,?_⟩
    have h₁ := hp _ (mem_face_iff.mp hm).1
    rw [wt_inward] at h₁ hv
    by_contra! h'
    rw [show m 1 = 0 by omega,Nat.cast_zero,mul_zero] at h₁
    omega
  unfold Bound at hs
  push Not at hs
  obtain ⟨m,hm,hx⟩ := hs
  refine ⟨l,1,hl,by decide,by simp,by simpa only [one_mul] using hp,m,by simpa only [one_mul] using hm,?_⟩
  have hw := (mem_face_iff.mp hm).2
  rw [wt_inward] at hw hx
  by_contra! h'
  rw [show m 1 = 0 by omega,Nat.cast_zero,mul_zero] at hw
  omega

theorem Residue.Source.companion [CharZero K] (h : Source P Q E F c)
    (hs : Starts P k) (hl : 0 < l) (he : 0 < E) (hc : c ≤ 0)
    (hp : Bound (inward l 1) P (-(E:ℤ))) :
    Bound (inward l 1) Q (-(F:ℤ)) := by
  by_cases hq : Q = 0
  · subst Q; exact bound_zero _ _
  obtain ⟨a,b,p,ha,hb,h₁,hP,hd⟩ := hs.terminal hl he hp
  obtain ⟨B,q,hQ⟩ := layer_exists a b F hq
  have hB : B ≤ 0 := by
    by_contra! hpos
    have hx := hP.bracket hQ
    obtain ⟨J,hj⟩ := h
    have hw := ((bound_x K (inward a b)).pow ((E:ℤ)+F-c).toNat).C_mul J
    have hh : (↑((E:ℤ)+F-c).toNat:ℤ)*inward a b 0 < 0+B+a-b*(E+F:ℤ) := by
      rw [inward_zero,Int.toNat_of_nonneg (by omega)]
      linear_combination b*hc + hpos + ha
    rw [hj,hw.face_zero hh,map_zero,mul_zero,sub_eq_zero] at hx
    rw [Int.cast_zero,zero_mul,zero_mul,eq_comm,mul_eq_zero] at hx
    exact hx.elim (mul_ne_zero (Int.cast_ne_zero.mpr hpos.ne') (hQ.ne hb))
      (mt derivative_eq_zero.mp (by omega))
  intro m hm
  have h₂ := hQ.top.bound _ hm
  rw [wt_inward] at h₂ ⊢
  apply le_of_mul_le_mul_left _ hb
  linear_combination h₂ + hB + (m 1:ℤ)*h₁

end J2
