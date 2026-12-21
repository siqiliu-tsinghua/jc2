module

public import J2.Poles.DoubleBox
public import J2.Transfer.Infinity

/-! # 无穷远处前两级的公共平移 -/

@[expose] public section
noncomputable section
namespace J2.Pair400
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] {P Q U V R S T H : Plane K}
    {a b c d e t z w J : K} {f g p q : K[X]} {i j m n l r s k : ℕ}

open MvPolynomial
variable {ξ : Weight} {A B : ℤ}

theorem corner_deg (hv : idx i m ∈ P.support) (hh : Bound (axis 1) P m)
    (hx : 0 < ξ 0) (hp : CornerBound ξ P i m) :
    (faceCol ξ (wt ξ (idx i m)) P).natDegree = m := by
  have ht := top_of_mem hp hv rfl
  have hle := ht.faceCol_order hx.ne' hv rfl
  rw [idx_right] at hle
  obtain ⟨d,hd,_,hy⟩ := ht.faceCol_term hx.ne'
  have hi := hh d hd
  rw [wt_axis] at hi
  omega

theorem outside (hp : Bound ξ P A) (hq : Bound ξ Q B)
    (hj : localJac 15 20 P Q = MvPolynomial.C J*x K^31) :
    localJac (A-ξ 0*15) (B-ξ 0*20)
      (reindex ξ A 1 P) (reindex ξ B 1 Q) =
      MvPolynomial.C ((-(ξ 0):ℤ)*J)*x K^(A+B-ξ 1-ξ 0*31).toNat := by
  have hw : inward (-(ξ 1)) (-(ξ 0)) = ξ := by funext i; fin_cases i <;> simp
  have he := inward_source (show Bound (inward (-(ξ 1)) (-(ξ 0))) P A from by rwa [hw])
    (show Bound (inward (-(ξ 1)) (-(ξ 0))) Q B from by rwa [hw]) hj
  rw [hw,neg_mul,neg_mul,neg_mul,neg_add_eq_sub,neg_add_eq_sub,← sub_eq_add_neg,
    ← sub_eq_add_neg] at he
  exact he

variable [CharZero K] [IsAlgClosed K]

theorem pure_high (hv : idx 135 30 ∈ P.support) (hh : Bound (axis 1) P 30)
    (hx : 0 < ξ 0) (hy : 4*ξ 0 ≤ ξ 1) (hp : CornerBound ξ P 135 30)
    (hj : localJac 15 20 P Q = MvPolynomial.C J*x K^31) (hn : J ≠ 0) :
    ∃ z : K, PureCorner ξ P 135 30 z := by
  have hd := corner_deg hv hh hx hp
  have hne := (top_of_mem hp hv rfl).faceCol_ne hx.ne'
  obtain ⟨B,hB⟩ := bound_exists Q ξ
  let A := wt ξ (idx 135 30)
  let D := (A-ξ 0*15).toNat
  let L := max B (ξ 0*20)
  let N := (L-ξ 0*20).toNat
  have hA : A = 135*ξ 0+30*ξ 1 := by norm_num [A,wt_idx]
  have hL : ξ 0*20 ≤ L := le_max_right ..
  have hD : A-ξ 0*15 = D := (Int.toNat_of_nonneg (by omega)).symm
  have hN : L-ξ 0*20 = N := (Int.toNat_of_nonneg (by omega)).symm
  have he := outside hp (hB.mono (show B ≤ L from le_max_left ..)) hj
  rw [hD,hN] at he
  by_contra! hno
  have hb := (show Bound ξ P A from hp).border_reindex 1
  have hg : (border (reindex ξ A 1 P)).natDegree = 30 := by rw [hb]; exact hd
  have hm := outer_alternative (by rw [hg]; decide) he
    (mul_ne_zero (Int.cast_ne_zero.mpr (by omega)) hn)
    (by omega) (by rw [hg]; change ((D:ℤ)+N-↑(A+L-ξ 1-ξ 0*31).toNat)*30 < D; omega)
    (by
      intro z hz
      rw [hg,hb] at hz
      exact hno z (full_multiplicity hne hd hz))
  have hm' : (D:ℤ)+N < ↑(A+L-ξ 1-ξ 0*31).toNat := hm.1
  omega
structure Outward (P Q : Plane K) (J : K) : Prop where
  point : idx 135 30 ∈ P.support
  top : Bound (axis 1) P 30
  source : localJac 15 20 P Q = MvPolynomial.C J*x K^31
  nz : J ≠ 0

omit [CharZero K] [IsAlgClosed K] in
theorem Outward.move (h : Outward P Q J) (p : K[X]) :
    Outward (translateY p P) (translateY p Q) J := by
  refine ⟨?_,h.top.translateY p,?_,h.nz⟩
  · have hh : Bound (axis 1) P (↑(30:ℕ)) := h.top
    apply MvPolynomial.mem_support_iff.mpr
    change entry _ _ _ ≠ 0
    rw [← slice_coeff,hh.translateY_top,slice_coeff]
    exact MvPolynomial.mem_support_iff.mp h.point
  simp [translateY,localJac_subst_y,h.source,along_dy,y]

theorem Outward.lower (h : Outward P Q J) (hi : 4 ≤ i)
    (hp : CornerBound (dir 1 (i+1:ℕ)) P 135 30) :
    ∃ p : K[X], p.eval 0 = 0 ∧ CornerBound (dir 1 i) (translateY p P) 135 30 := by
  obtain ⟨z,hz⟩ := pure_high h.point h.top (by simp) (by simp; omega) hp h.source h.nz
  obtain ⟨hb,hm⟩ := hz.translate hp (by simp) (n := i+1) (by simp)
  let p := Polynomial.C z*Polynomial.X^(i+1)
  have he : translateY p = subst (x K) (shiftY (i+1) z) := by simp [translateY,p,shiftY]
  refine ⟨p,by simp [p],?_⟩
  rw [← he] at hb hm
  refine advance_corner hb hm (by decide) (by simp) (by simp) (by simp) ?_
  intro u t hu ht hw
  have hw' := h.move p
  refine pure_high hw'.point hw'.top ?_ ?_ hw hw'.source hw'.nz
  · simp only [blend,dir_zero,mul_one]
    omega
  simp only [blend,dir_one,dir_zero,mul_one,Nat.cast_add,Nat.cast_one]
  have hi' : (4:ℤ) ≤ i := by omega
  nlinarith

omit [CharZero K] [IsAlgClosed K] in
theorem translate_sum (p q : K[X]) (P : Plane K) :
    translateY (p+q) P = translateY q (translateY p P) := by
  simp only [translateY,subst_subst,subst_x,map_add,subst_y,subst_along,add_assoc,add_comm (along p)]

theorem Outward.lower_two (h : Outward P Q J) (hp : Bound (dir 1 6) P 315) :
    ∃ p : K[X], p.eval 0 = 0 ∧ Bound (dir 1 4) (translateY p P) 255 := by
  obtain ⟨p,he,hh⟩ := h.lower (i := 5) (by decide) (by norm_num [CornerBound, wt_idx]; exact hp)
  obtain ⟨q,hf,hq⟩ := (h.move p).lower (i := 4) (by decide) hh
  exact ⟨p+q,by simp [he,hf],by rw [translate_sum]; norm_num [CornerBound, wt_idx] at hq; exact hq⟩

end J2.Pair400
