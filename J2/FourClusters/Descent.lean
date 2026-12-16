module

public import J2.FourClusters.Weighted

/-! # Only the order nine child contributes to the first seven global residues -/

@[expose] public section
noncomputable section
namespace J2.FourClusters
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K]
    {P Q H R U V T W G A B D E : Plane K} {J u v w p q z a b l c : K}
    {f g L M : K[X]} {m n i j k N : ℕ}

variable {d e r s t : K}


theorem translate_value (hv : Value P Q m N i v) (hm : 0 < m) (hf : f.eval 0 = 0) :
    Value (translateY f P) (translateY f Q) m N i v := by
  obtain ⟨U,R,h,hu,hr⟩ := hv
  obtain ⟨V,H,Z,T,hc,hp,hq⟩ := h.data
  have hl : Bound (axis 1) R (↑(m-1:ℕ)) := by rw [Nat.cast_sub hm,Nat.cast_one]; exact h.low
  have hl' : Low (translateY f R) m := by
    have := hl.translateY f
    rw [Nat.cast_sub hm,Nat.cast_one] at this
    exact this
  refine ⟨_,_,⟨⟨h.monic.bound.translateY f,(h.monic.bound.translateY_top f).trans h.monic.top⟩,
    hl',translateY f V,translateY f H,translateY f Z,translateY f T,?_,?_,?_⟩,
    (translateY_border hf _).trans hu,?_⟩
  · rwa [translateY_border hf,translateY_border hf]
  · simp [translateY,hp]
  · simp [translateY,hq]
  rw [← slice_coeff,hl.translateY_top,slice_coeff,hr]

theorem recenter_value (hv : Value (center b P) (center b Q) m N i v)
    (hm : 0 < m) (hf : f.eval 0 = b) :
    Value (translateY f P) (translateY f Q) m N i v := by
  have ht (W : Plane K) : translateY (f-C b) (center b W) = translateY f W := by
    simp [translateY,center,subst_subst,add_assoc]
  have h := translate_value hv hm (show (f-C b).eval 0 = 0 by simp [hf])
  rwa [ht,ht] at h

theorem View.bound (h : View P Q b f A B) :
    Bound (inward 15 4) (translateY f P) (-135) := by
  intro d hd
  rw [wt_inward]
  by_contra! hlt
  apply MvPolynomial.mem_support_iff.mp hd
  rw [← idx_eta d]
  change entry _ _ _ = 0
  rw [← entry_zoom 15 (by decide : 0 < 4),h.left]
  exact entry_x_pow_mul (by omega) _ _

theorem View.plane (h : View P Q b f A B) : focus 15 4 9 (translateY f P) = A := by
  apply mul_left_cancel₀ (pow_ne_zero 135 (MvPolynomial.X_ne_zero 0 : x K ≠ 0))
  exact (zoom_eq (a := 15) (b := 4) (m := 135) h.bound).symm.trans h.left

variable [CharZero K] [IsAlgClosed K]

theorem Site.heavy (s : Site P Q a b l J) (h : View P Q b f A B)
    (hv : AtIndex P (G*Q) 12 200 i v) (hi : i ≤ 21) :
    Value (translateY f P) (translateY f (G*Q)) 9 200 i v := by
  have hs : Source P Q 36 48 9 := ⟨J,s.equation⟩
  have hp : border P = C (a^3)*((X-C b)^9*(X-C l)^3) := by
    rw [s.first,map_pow]; ring
  apply recenter_value _ (by decide) h.base
  exact AtIndex.only (k := 9) (l := 3) hv (by decide) (by decide) (by omega)
    (pow_ne_zero _ s.hn) s.sep hp (hs.multiple G) (by decide) (by omega)

theorem descend (hp : Bound (inward 1 1) (center z P) (-12))
    (hq : Bound (inward 1 1) (center z Q) (-16))
    (s : Site (focus 1 1 12 (center z P)) (focus 1 1 16 (center z Q)) a b l J)
    (h : View (focus 1 1 12 (center z P)) (focus 1 1 16 (center z Q)) b f A B)
    (hi : i ≤ 26) (hv : Value (center z P) (center z (G*Q)) 12 400 i v) :
    (i < 20 ∧ v = 0) ∨ (20 ≤ i ∧ AtIndex A (scope (curve z f) G*B) 9 25 (4*(i-20)) v) := by
  have h₁ : zoom 1 1 (center z (G*Q)) =
      x K^16*(zoom 1 1 (center z G)*focus 1 1 16 (center z Q)) := by
    rw [map_mul,map_mul,zoom_eq (a := 1) (b := 1) (m := 16) hq,mul_left_comm]; rfl
  by_cases h₅ : i < 5
  · refine .inl ⟨by omega,?_⟩
    by_contra hn
    have := hv.zoom_min hn (by decide) (by decide : 0 < 1) (by decide : 0 < 1) hp ⟨_,h₁⟩ (by decide)
    omega
  have ht := s.heavy h (hv.zoom_to (by decide) (by decide) (by decide) hp h₁
    (by omega : i-5+16 = 1*i+1*(12-1)) (by decide)) (by omega)
  have h₂ : zoom 15 4 (translateY f (zoom 1 1 (center z G)*focus 1 1 16 (center z Q))) =
      x K^180*(scope (curve z f) G*B) := by
    rw [map_mul,map_mul,telescope,h.right,mul_left_comm]
  by_cases h₂₀ : i < 20
  · refine .inl ⟨h₂₀,?_⟩
    by_contra hn
    have := ht.zoom_min hn (by decide) (by decide : 0 < 15) (by decide : 0 < 4)
      h.bound ⟨_,h₂⟩ (by decide)
    omega
  refine .inr ⟨by omega,?_⟩
  rw [← h.plane]
  exact ht.zoom_to (by decide) (by decide) (by decide) h.bound h₂ (by omega) (by decide)

end J2.FourClusters
