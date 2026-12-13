module

public import J2.NinetyNine.EightSupport
public import J2.Seven.Entry

/-! # The upper sector of the sevenfold branch -/

@[expose] public section
noncomputable section
namespace J2
open Residue Double

variable {K : Type*} [Field K] {P Q R : Plane K} {f : Polynomial K} {J : K}
  {w : Weight} {A : ℤ} {l : ℕ}

namespace Double.Strip

variable {D c B k γ : ℕ} (h : Strip D c B k γ P Q R f J)
include h

open MvPolynomial in
theorem shear (hl : 0 < l) (hu : l ≤ γ) (z : K) :
    ∃ R', Strip D c B k γ (subst (x K) (shiftY l z) P) (subst (x K) (shiftY l z) Q) R' f J := by
  have hb : Bound (dir 1 (↑γ)) (shiftY l z) (↑γ) :=
    bound_shiftY (by rw [dir_zero,dir_one]; omega) z
  have hp := h.table.first.subst (bound_x _ _) hb
  have hq := h.table.second.subst (bound_x _ _) hb
  have hm : MonicY (subst (x K) (shiftY l z) P) (2*B) := by
    refine ⟨hp.axis_of_level (by simp; omega),?_⟩
    rw [show shiftY l z = moveY (-(Polynomial.C z*Polynomial.X^l)) by simp [shiftY,moveY],
      h.table.monic.bound.slice_moveY,h.table.monic.top]
  obtain ⟨a,_,ha⟩ := h.simple
  have := (order_le_degree f a).trans_eq h.deg
  obtain ⟨R',ht⟩ := Residue.table hm (by omega) (by omega) hp hq
  refine ⟨R',⟨h.monic,h.deg,h.root,h.simple,?_,?_,h.jn,?_,h.dp,h.bound⟩,ht⟩
  · rw [border_subst,h.first]; simp [shiftY,hl.ne']
  · rw [border_subst,h.second]; simp [shiftY,hl.ne']
  · rw [localJac_subst_y,h.equation]; simp [shiftY,x,y]

end Double.Strip

namespace Seven
theorem vertex (h : Strip 4 3 8 7 5 P Q R f J) : idx 0 16 ∈ P.support := by
  have hh := h.table.monic.border_top
  rw [border_coeff] at hh
  exact MvPolynomial.mem_support_iff.mpr (hh.trans_ne one_ne_zero)

section

variable (h : Column 4 3 8 7 P Q f J)
include h

open Polynomial in
theorem tall : Tall P 8 3 (f^2) := by
  have hn := pow_ne_zero 2 h.monic.ne_zero
  have hd : (f^2).natDegree = 16 := by rw [natDegree_pow,h.deg]
  have ht : (f^2).rootMultiplicity 0 = 14 := by rw [order_pow h.monic.ne_zero,h.root]
  refine ⟨by decide,by decide,layer_border h.first hn _,?_,by rw [hd]; decide⟩
  intro z hz
  rw [hd] at hz
  obtain ⟨c,hc,he⟩ := full_multiplicity hn hd hz
  by_cases h₀ : z = 0
  · rw [h₀,ht] at hz; contradiction
  have hh := (rootMultiplicity_pos hn).mp (show 0 < (f^2).rootMultiplicity 0 by omega)
  rw [IsRoot,he,eval_mul,eval_C,eval_pow,eval_sub,eval_X,eval_C,zero_sub] at hh
  exact mul_ne_zero hc (pow_ne_zero _ (neg_ne_zero.mpr h₀)) hh

variable [CharZero K] [IsAlgClosed K]

theorem outer : Guides P 8 Q 12 12 ∧
    ∀ ⦃w A⦄, 0 < w 1 → w 0 ≠ 0 → w 0*8 < A → Top w P A →
      ∀ z : K, 8 ∣ (faceCol w A P).rootMultiplicity z := by
  obtain ⟨hg,ht⟩ := (tall h).outer (layer_border h.second (pow_ne_zero _ h.monic.ne_zero) 12)
    h.jn (by decide : (↑(17:ℕ):ℤ) = 8+12-3) h.equation
  refine ⟨hg,?_⟩
  intro w A hw hx ha hp z
  obtain ⟨h₁,h₂⟩ := ht hw hx ha hp z
  omega

end

variable (h : Strip 4 3 8 7 5 P Q R f J)
include h
variable [CharZero K] [IsAlgClosed K]

/-- The coefficient at order four witnesses an actual pole at the new face.
At equality the first integral step is retained. -/
theorem witness (hx : 0 < w 0) (hw : w 0 < 2*w 1) (hu : w 1 ≤ 5*w 0)
    (hp : Level w P 16) :
    ∃ (z : K) (k : ℕ), (k = 8 ∨ k = 16) ∧
      (faceCol w (16*w 1) P).rootMultiplicity z = k ∧
      16*w 1-8*w 0 ≤ w 1*k ∧
      (w 1*k = 16*w 1-8*w 0 →
        Bound (inward 1 1) (center z (reindex w (16*w 1) 1 P)) (-(k:ℤ))) := by
  let a := (w 1).toNat
  let b := (w 0).toNat
  let u := (5*w 0-w 1).toNat
  have ha : (a:ℤ) = w 1 := Int.toNat_of_nonneg (by omega)
  have hb : (b:ℤ) = w 0 := Int.toNat_of_nonneg hx.le
  have hu' : (u:ℤ) = 5*w 0-w 1 := Int.toNat_of_nonneg (by omega)
  have he : dir (b:ℤ) (a:ℤ) = w := by
    rw [ha,hb]
    funext i; fin_cases i <;> rfl
  have ht : u*16 < b*72 := by omega
  have hr : Source (invert 5 16 P) (invert 5 24 Q) 72 108 2 :=
    h.table.source h.source (by decide) (by decide) (by decide)
  obtain ⟨z,k,hk,hk',hz,hb',hsharp⟩ := h.table.witness (by decide) hr (by decide)
    (i := 4) (entry_four h) (by decide : 4+41+(16-1)*5 = 24*5)
    (show 0 < b by omega) (a := a) (by rw [he]; exact hp)
    (show u+a = b*5 by omega) ht
  rw [he,ha] at hz hsharp
  norm_num at hz hsharp hb'
  have hd := (outer h.toColumn).2 (show 0 < w 1 by omega) hx.ne' (by omega : w 0*8 < 16*w 1)
    (top_of_mem hp (vertex h) (by simp [wt_idx])) z
  rw [hz] at hd
  have ht' : (↑(b*72-u*16:ℕ):ℤ) = 16*w 1-8*w 0 := by omega
  have he' : (↑(b*72-u*16:ℕ):ℤ)+↑(b*41+u*15:ℕ)-↑(b*108:ℕ) = w 1 := by omega
  norm_num at he'
  rw [he',ht'] at hb' hsharp
  exact ⟨z,k,by omega,hz,by omega,fun hh => hsharp (by omega)⟩

theorem pure_above (hx : 0 < w 0) (hw : w 0 < w 1) (hu : w 1 ≤ 5*w 0)
    (hp : Level w P 16) : ∃ z : K, PureRow w P 16 z := by
  obtain ⟨z,k,hk,hz,ht,_⟩ := witness h hx (by omega) hu hp
  have h₁ : k = 16 := by
    rcases hk with rfl|rfl <;> norm_num at ht <;> omega
  exact ⟨z,full_multiplicity ((top_of_mem hp (vertex h) (by simp [wt_idx])).faceCol_ne hx.ne')
    (hp.faceCol_degree (vertex h) hx (hx.trans hw)) (hz.trans h₁)⟩

theorem lower (hl : 1 ≤ l) (hu : l ≤ 5) (hp : Level (dir 1 l) P 16) :
    ∃ U V R', Strip 4 3 8 7 5 U V R' f J ∧ Level (dir 1 1) U 16 := by
  induction l,hl using Nat.le_induction generalizing P Q R with
  | base => exact ⟨P,Q,R,h,by simpa using hp⟩
  | succ r hr ih =>
    obtain ⟨z,hz⟩ := pure_above h (by simp) (by rw [dir_zero,dir_one]; omega)
      (by rw [dir_zero,dir_one]; omega) hp
    obtain ⟨hb,hm⟩ := hz.translate hp (by simp) (n := r+1) (by simp)
    obtain ⟨S,hh⟩ := h.shear (by omega) hu z
    refine ih hh (by omega) (advance hb hm (by decide) (by simp) rfl (by simp) ?_)
    intro u t hu' ht h₁
    apply pure_above hh _ _ _ h₁
    · simp [blend]; omega
    · simp only [blend,dir_zero,dir_one,Nat.cast_add,Nat.cast_one]
      nlinarith
    · simp only [blend,dir_zero,dir_one,Nat.cast_add,Nat.cast_one]
      nlinarith

end Seven
end J2
