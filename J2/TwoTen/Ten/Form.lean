module

public import J2.TwoTen.Ten.Infinity
public import J2.TwoSeven.Corner

/-! # Reversing the T coordinate and homogenizing the source -/

@[expose] public section
noncomputable section
namespace J2.TwoTen.Ten
open MvPolynomial Residue

variable {K : Type*} [Field K] {P Q : Plane K} {s : ℕ} {e δ z a m c J : K}

def turnW (s : ℕ) (P : Plane K) := cross ↑(2*s) (back s P)
def slide (e δ : K) := subst (x K) (y K-C e-C δ*x K)
def path (c a m : K) := y K+C m*x K+C a*x K^2+C c*x K^3
def target (J e δ c a m : K) :=
  C J*path c a m*((1+C e*x K)*path c a m+C δ*C e^2*x K^3)

structure Form (s : ℕ) (e δ a m : K) (P : Plane K) : Prop where
  width : Bound (axis 0) P s
  height : Bound (axis 1) P ↑(2*s)
  low : Bound (inward 3 1) (trim a m P) (-↑s)
  high : Bound (inward 2 1) (slide e δ (turnW s P)) (-↑(2*s:ℕ))

structure Pair (P Q : Plane K) (J e δ c a m : K) : Prop where
  left : Form 3 e δ a m P
  right : Form 5 e δ a m Q
  eqn : localJac 3 5 P Q = target J e δ c a m

theorem back_bound (h : Bound (axis 0) P s) : Bound (axis 0) (back s P) s := by
  unfold back
  rw [show axis 0 = dir 1 0 by funext i; fin_cases i <;> rfl] at h ⊢
  exact h.invert_level

theorem back_twice (h : Bound (axis 0) P s) : back s (back s P) = P := by
  rw [P.as_sum,back,back,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hh := h _ hd
  rw [wt_axis] at hh
  rw [reindex_monomial,reindex_monomial,wt_axis,wt_axis,idx_left,idx_right]
  rw [show ((s:ℤ)-↑((s:ℤ)-d 0).toNat).toNat = d 0 by omega,idx_eta]

theorem Sheet.form (h : Sheet s δ z c a m P) : Form s 1 δ a m (back s P) := by
  refine ⟨back_bound h.width,reindex_y _ h.height,h.trim_bound,?_⟩
  rw [turnW,back_twice h.width,slide,map_one]
  exact h.slant_bound

theorem Sheet.lead (h : Sheet s δ z c a m P) :
    entry (back s P) 0 (2*s) = (z^2)^s := by
  have ht := back_entry h.width (le_refl _) (2*s)
  rw [Nat.sub_self,← slice_coeff P,h.top,mul_pow,← map_pow,Polynomial.coeff_C_mul] at ht
  have hm := (Polynomial.monic_X_add_C (1:K)).pow s
  have hh := hm.coeff_natDegree
  rw [Polynomial.natDegree_pow,Polynomial.natDegree_X_add_C,mul_one,map_one,add_comm] at hh
  rw [hh,mul_one] at ht
  exact ht

theorem back_source (hp : Bound (axis 0) P 3) (hq : Bound (axis 0) Q 5)
    (hj : jac P Q = source J δ c a m) :
    localJac 3 5 (back 3 P) (back 5 Q) = target J 1 δ c a m := by
  have ht := hp.reindex_bracket hq 1 0 0
  have he : weightedEuler (axis 0) P * pderiv 1 Q - pderiv 1 P * weightedEuler (axis 0) Q =
      x K * jac P Q := by
    simp [weightedEuler,axis,jac]
    ring
  norm_num only [zero_add,Int.cast_zero,zero_mul,he,hj] at ht
  change localJac 3 5 (back 3 P) (back 5 Q) =
    reindex (axis 0) 8 1 (x K * source J δ c a m) at ht
  have hx : Bound (axis 0) (x K) 1 := bound_x K _
  have hx' : reindex (axis 0) 1 1 (x K) = 1 := by
    rw [show x K = monomial (idx 1 0) 1 by simp [monomial_pair],reindex_term]
    simp [wt_axis]
  have hu : Bound (axis 0) (1+x K) 1 := ((unit_bound K _).mono (by decide)).add hx
  have hv := near_horizontal c a m
  have hw : Bound (axis 0) (C δ*x K) 4 := (hx.C_mul δ).mono (by decide)
  have hb : Bound (axis 0) ((1+x K)*near c a m+C δ*x K) 4 := (hu.mul hv).add hw
  have hs : Bound (axis 0) (source J δ c a m) 7 := (hv.C_mul J).mul hb
  rw [ht,show (8:ℤ) = 1+7 by decide,hx.reindex_mul hs,hx',one_mul,source,
    show (7:ℤ) = 3+4 by decide,(hv.C_mul J).reindex_mul hb,reindex_C_mul,
    reverse_near,map_add,show reindex (axis 0) 4 1 ((1+x K)*near c a m) =
      _ from hu.reindex_mul hv 1,map_add,reverse_near,hx',reindex_C_mul,
    hx.reindex_raise (by decide : (1:ℤ) ≤ 4),hx',← map_one (C : K →+* Plane K),reindex_C]
  norm_num [target,path,add_comm]

structure Rect (s : ℕ) (P : Plane K) : Prop where
  width : Bound (axis 0) P s
  height : Bound (axis 1) P ↑(2*s)

theorem Form.rect (h : Form s e δ a m P) : Rect s P := ⟨h.width,h.height⟩

theorem Rect.entry_turn (h : Rect s P) (i j : ℕ) :
    entry (turnW s P) i j = if i ≤ 2*s ∧ j ≤ s then entry P (s-j) (2*s-i) else 0 := by
  have hy : Bound (axis 1) (back s P) ↑(2*s) := reindex_y _ h.height
  by_cases hi : i ≤ 2*s ∧ j ≤ s
  · rw [ite_eq_left hi,turnW,cross,← slice_coeff,
      hy.cross_slice,Polynomial.coeff_reflect,Polynomial.revAt_le hi.1,coeffX_coeff]
    have hh := back_entry h.width (Nat.sub_le s j) (2*s-i)
    rwa [Nat.sub_sub_self hi.2] at hh
  rw [ite_eq_right hi]
  by_contra hn
  have hm : idx i j ∈ (turnW s P).support := mem_support_iff.mpr hn
  obtain ⟨v,hv,ht⟩ := reindex_hit hm
  have he := back_bound h.width _ hv
  rw [wt_axis] at he
  rw [wt_axis,idx_eq_iff] at ht
  omega

theorem Rect.dilated (h : Rect s P) (t u b : K) : Rect s (dilate t u b P) :=
  ⟨h.width.dilate _ _ _,h.height.dilate _ _ _⟩

theorem Rect.turn_scale (h : Rect s P) {t u : K} (ht : t ≠ 0) (hu : u ≠ 0) (b : K) :
    turnW s (dilate t u b P) = dilate u⁻¹ t⁻¹ (b*t^s*u^(2*s)) (turnW s P) := by
  apply MvPolynomial.ext
  intro d
  obtain ⟨i,j,rfl⟩ : ∃ i j, d = idx i j := ⟨_,_,(idx_eta d).symm⟩
  rw [← entry,← entry,(h.dilated ..).entry_turn,entry_dilate u⁻¹,h.entry_turn]
  split
  · rename_i hi
    rw [entry_dilate,pow_sub₀ _ ht hi.2,pow_sub₀ _ hu hi.1,inv_pow,inv_pow]
    ring
  rw [mul_zero]

end J2.TwoTen.Ten
