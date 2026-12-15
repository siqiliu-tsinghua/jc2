module

public import J2.Sixteen.Orders

/-! # The only nontrivial exterior slope above the diagonal is two -/

@[expose] public section
noncomputable section
namespace J2.Sixteen
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G R : Plane K} {z w v J : K} {f L : K[X]} {i j q : ℕ}
    {b : K} {a d e k n m N : ℕ}
    {W : Weight} {A : ℤ}


omit [CharZero K] [IsAlgClosed K] in
private theorem small_gap (hy : W 0 < W 1) (ht : 5*W 1 ≤ 6*W 0) :
    Gaps 5 (faceCol W A P) := by
  intro i j hi hj hij
  obtain ⟨u,hu,he⟩ := profile_hit (i := 1) hi
  obtain ⟨v,hv,hf⟩ := profile_hit (i := 1) hj
  have h₁ := (mem_face_iff.mp hu).2
  have h₂ := (mem_face_iff.mp hv).2
  rw [wt_pair,he] at h₁
  rw [wt_pair,hf] at h₂
  have hh : ((u 0:ℤ)+i-(v 0+j))*W 0 = ((j:ℤ)-i)*(W 1-W 0) := by
    linear_combination h₁-h₂
  have hp : 0 < (u 0:ℤ)+i-(v 0+j) :=
    pos_of_mul_pos_left (hh.symm ▸ mul_pos (by omega : (0:ℤ) < (j:ℤ)-i)
      (sub_pos.mpr hy)) (by omega)
  have hb := mul_le_mul_of_nonneg_right (show 1 ≤ (u 0:ℤ)+i-(v 0+j) by omega)
    (by omega : 0 ≤ W 0)
  rw [one_mul,hh] at hb
  have := lt_of_mul_lt_mul_right ((show 4*(W 1-W 0) < W 0 by omega).trans_le hb)
    (sub_pos.mpr hy).le
  omega

private theorem integral {a b : ℤ} (ha : 0 < a) (hb : a < b) (hu : b < 4*a)
    (hd : 40*b-a*40 ∣ (a*4-b)*20) (he : a ∣ 2*b) : b = 2*a := by
  have h := Int.le_of_dvd (show 0 < (a*4-b)*20 by omega) hd
  obtain ⟨k,hk⟩ := he
  have hlo : 2 < k := lt_of_mul_lt_mul_left (by omega) ha.le
  have hhi : k ≤ 4 := le_of_mul_le_mul_left (by omega) ha
  rcases (show k = 3 ∨ k = 4 by omega) with rfl|rfl
  · obtain ⟨l,hl⟩ := hd
    have : 2 < l := lt_of_mul_lt_mul_left (by omega) (show 0 ≤ 40*b-a*40 by omega)
    have : l < 3 := lt_of_mul_lt_mul_left (by omega) (show 0 ≤ 40*b-a*40 by omega)
    omega
  · omega

namespace Fifth
variable (h : Fifth P Q R H f L J b)
include h

theorem large (hx : 0 < W 0) (hy : W 0 < W 1) (hp : Level W P 40)
    (hh : ¬∃ z, PureRow W P 40 z) : 6*W 0 < 5*W 1 := by
  have ht := top_of_mem hp h.vertex (by simp [wt_idx])
  have hf := ht.faceCol_ne hx.ne'
  have hd := hp.faceCol_degree h.vertex hx (hx.trans hy)
  have hl := lt_of_le_of_ne ((order_le_degree _ (0:K)).trans_eq hd)
    (fun hz => hh ⟨0,full_multiplicity hf hd hz⟩)
  by_contra! hw
  obtain ⟨t,_,hp',ht'⟩ := (small_gap hy hw).order_at_zero hf (hl.trans_eq hd.symm)
  have := Nat.le_of_dvd hp' (h.toColumn.tens hx (hx.trans hy) (by norm_num; omega) ht t)
  rw [hd] at ht'
  omega

theorem half (hx : 0 < W 0) (hy : W 0 < W 1) (hp : Level W P 40)
    (hh : ¬∃ z, PureRow W P 40 z) (t : K) (ht : 0 < (faceCol W (40*W 1) P).rootMultiplicity t) :
    (faceCol W (40*W 1) P).rootMultiplicity t = 20 := by
  have hu := top_of_mem hp h.vertex (by simp [wt_idx])
  have hf := hu.faceCol_ne hx.ne'
  have hd := hp.faceCol_degree h.vertex hx (hx.trans hy)
  have hlt := lt_of_le_of_ne ((order_le_degree _ t).trans_eq hd)
    (fun hz => hh ⟨t,full_multiplicity hf hd hz⟩)
  have := h.twenties hx (h.large hx hy hp hh) (by norm_num; omega) hu t
  norm_num at this hlt
  omega

theorem pure (hx : 0 < W 0) (hy : W 0 < W 1) (hne : W 1 ≠ 2*W 0)
    (hp : Level W P 40) : ∃ t, PureRow W P 40 t := by
  have ht := top_of_mem hp h.vertex (by simp [wt_idx])
  have hf := ht.faceCol_ne hx.ne'
  have hd := hp.faceCol_degree h.vertex hx (hx.trans hy)
  by_contra hh
  obtain ⟨hu,z,hz,hdiv⟩ := outer_pole (E := 40) (F := 60) (c := 4) h.equation
    h.jn rfl h.vertex (by decide) (by decide) hx (hx.trans hy)
    (by norm_num; omega) hp hh
  norm_num at hdiv hu
  rw [h.half hx hy hp hh z hz] at hdiv
  have hg : Gaps 3 (faceCol W (40*W 1) P) :=
    no_half_gap (fun he => hne (integral hx hy (by omega) hdiv he))
  have hl := lt_of_le_of_ne ((order_le_degree _ (0:K)).trans_eq hd)
    (fun hz => hh ⟨0,full_multiplicity hf hd hz⟩)
  norm_num at hl hd
  obtain ⟨t,_,hp',ht'⟩ := hg.order_at_zero hf (by omega)
  rw [h.half hx hy hp hh t hp',hd] at ht'
  omega

end Fifth

/-- Either the pair is lowered to total degrees 40 and 60, or both
    blocks on the slope two face have size twenty. -/
def Reverse (P : Plane K) : Prop :=
  Level (dir 1 2) P 40 ∧ ¬∃ z, PureRow (dir 1 2) P 40 z

theorem Fifth.descend (h : Fifth P Q R H f L J b)
    (hn : 1 ≤ n) (ht : n ≤ 6) (hp : Level (dir 1 n) P 40) :
    ∃ U V T, Fifth U V T H f L J b ∧ (Level (dir 1 1) U 40 ∨ Reverse U) := by
  induction n,hn using Nat.le_induction generalizing P Q R with
  | base => exact ⟨P,Q,R,h,Or.inl hp⟩
  | succ n hn ih =>
    by_cases hh : ∃ z, PureRow (dir 1 (↑(n+1:ℕ))) P 40 z
    · obtain ⟨t,hs⟩ := hh
      obtain ⟨hu,hm⟩ := hs.translate hp (by simp) (n := n+1) (by simp)
      have h' := h.shear (by omega : 1 < n+1) ht t
      refine ih h' (by omega) (advance hu hm (by decide) (by simp) rfl (by simp) ?_)
      intro a c ha hc hw
      apply h'.pure _ _ _ hw
      all_goals simp [blend]; rcases (show n = 1 ∨ 2 ≤ (n:ℤ) by omega) with rfl|hn'
      all_goals first | norm_num; omega | nlinarith
    have : n = 1 := by
      by_contra hne
      exact hh (h.pure (by simp) (by simp; omega) (by simp; omega) hp)
    subst n
    exact ⟨P,Q,R,h,Or.inr ⟨hp,hh⟩⟩

theorem Fifth.exterior (h : Fifth P Q R H f L J b) :
    ∃ U V T, Fifth U V T H f L J b ∧ (Level (dir 1 1) U 40 ∨ Reverse U) :=
  h.descend (by decide : 1 ≤ 6) le_rfl h.table.first

end J2.Sixteen
