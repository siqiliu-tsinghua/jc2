module

public import J2.Local.Right
public import J2.Residue.Sharp
public import J2.NinetyNine.EightEntry

/-! # The upper sector of the eightfold branch -/

@[expose] public section
noncomputable section
namespace J2.NinetyNine
open Residue

variable {K : Type*} [Field K] {P Q R : Plane K} {f : Polynomial K} {J : K}
  {w : Weight} {A : ℤ} {l : ℕ}

namespace Data
variable (h : Data 8 P Q R f J)
include h

theorem vertex : idx 0 18 ∈ P.support := by
  have hh := h.table.monic.border_top
  rw [border_coeff] at hh
  exact MvPolynomial.mem_support_iff.mpr (hh.trans_ne one_ne_zero)

open MvPolynomial in
theorem shear (hl : 0 < l) (hu : l ≤ 4) (z : K) :
    ∃ R', Data 8 (subst (x K) (shiftY l z) P) (subst (x K) (shiftY l z) Q) R' f J := by
  have hb : Bound (dir 1 (↑(4:ℕ))) (shiftY l z) (↑(4:ℕ)) :=
    bound_shiftY (by rw [dir_zero,dir_one]; omega) z
  have hp := h.table.first.subst (bound_x _ _) hb
  have hq := h.table.second.subst (bound_x _ _) hb
  have hm : MonicY (subst (x K) (shiftY l z) P) 18 := by
    refine ⟨hp.axis_of_level (by decide),?_⟩
    rw [show shiftY l z = moveY (-(Polynomial.C z*Polynomial.X^l)) by simp [shiftY,moveY],
      h.table.monic.bound.slice_moveY,h.table.monic.top]
  obtain ⟨R',ht⟩ := Residue.table hm (by decide) (by decide) hp hq
  refine ⟨R',ht,h.monic,h.deg,h.root,?_,?_,h.jn,?_⟩
  · rw [border_subst,h.first]; simp [shiftY,hl.ne']
  · rw [border_subst,h.second]; simp [shiftY,hl.ne']
  · rw [localJac_subst_y,h.equation]; simp [shiftY,x,y]

end Data

namespace Cluster
variable (h : Cluster 8 P Q R f J)
include h

open Polynomial in
theorem tall : Tall P 6 2 (f^2) := by
  have hn := pow_ne_zero 2 h.monic.ne_zero
  have hd : (f^2).natDegree = 18 := by rw [natDegree_pow,h.deg]
  have ht : (f^2).rootMultiplicity 0 = 16 := by rw [order_pow h.monic.ne_zero,h.root]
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

theorem outer : Guides P 6 Q 9 9 ∧
    ∀ ⦃w A⦄, 0 < w 1 → w 0 ≠ 0 → w 0*6 < A → Top w P A →
      ∀ z : K, 6 ∣ (faceCol w A P).rootMultiplicity z := by
  obtain ⟨hg,ht⟩ := h.tall.outer (layer_border h.second (pow_ne_zero _ h.monic.ne_zero) 9)
    h.jn (by decide : (↑(13:ℕ):ℤ) = 6+9-2) h.equation
  refine ⟨hg,?_⟩
  intro w A hw hx ha hp z
  obtain ⟨h₁,h₂⟩ := ht hw hx ha hp z
  omega

end Cluster

namespace Data
variable [CharZero K] [IsAlgClosed K]
variable (h : Data 8 P Q R f J)
include h

theorem outer : Guides P 6 Q 9 9 ∧
    ∀ ⦃w A⦄, 0 < w 1 → w 0 ≠ 0 → w 0*6 < A → Top w P A →
      ∀ z : K, 6 ∣ (faceCol w A P).rootMultiplicity z := h.cluster.outer

theorem guide (hw : 0 < w 1) (ha : w 0*6 < A) (hp : Top w P A) :
    ∃ B, Top w Q B ∧ 2*B = 3*A := by
  obtain ⟨B,hq⟩ := top_exists w (show Q ≠ 0 from fun hz =>
    pow_ne_zero 3 h.monic.ne_zero (h.second.symm.trans (by rw [hz,map_zero])))
  have he := h.outer.1 hw ha hp hq
  exact ⟨B,hq,by omega⟩

/-- The coefficient at order three witnesses an actual pole at the new face.
At equality the first integral step is retained. -/
theorem witness (hx : 0 < w 0) (hw : w 0 < 3*w 1) (hu : w 1 ≤ 4*w 0)
    (hp : Level w P 18) :
    ∃ (z : K) (k : ℕ), (k = 6 ∨ k = 12 ∨ k = 18) ∧
      (faceCol w (18*w 1) P).rootMultiplicity z = k ∧
      18*w 1-6*w 0 ≤ w 1*k ∧
      (w 1*k = 18*w 1-6*w 0 →
        Bound (inward 1 1) (center z (reindex w (18*w 1) 1 P)) (-(k:ℤ))) := by
  let a := (w 1).toNat
  let b := (w 0).toNat
  let u := (4*w 0-w 1).toNat
  have ha : (a:ℤ) = w 1 := Int.toNat_of_nonneg (by omega)
  have hb : (b:ℤ) = w 0 := Int.toNat_of_nonneg hx.le
  have hu' : (u:ℤ) = 4*w 0-w 1 := Int.toNat_of_nonneg (by omega)
  have he : dir (b:ℤ) (a:ℤ) = w := by
    rw [ha,hb]
    funext i; fin_cases i <;> rfl
  have ht : u*18 < b*66 := by omega
  obtain ⟨z,k,hk,hk',hz,hb',hsharp⟩ := h.table.witness (by decide) h.reverse (by decide)
    h.entry_three (by decide : 3+37+(18-1)*4 = 27*4)
    (show 0 < b by omega) (a := a) (by rw [he]; exact hp)
    (show u+a = b*4 by omega) ht
  rw [he,ha] at hz hsharp
  norm_num at hz hsharp hb'
  have hd := h.outer.2 (show 0 < w 1 by omega) hx.ne' (by omega : w 0*6 < 18*w 1)
    (top_of_mem hp h.vertex (by simp [wt_idx])) z
  rw [hz] at hd
  have ht' : (↑(b*66-u*18:ℕ):ℤ) = 18*w 1-6*w 0 := by omega
  have he' : (↑(b*66-u*18:ℕ):ℤ)+↑(b*37+u*17:ℕ)-↑(b*99:ℕ) = w 1 := by omega
  norm_num at he'
  rw [he',ht'] at hb' hsharp
  exact ⟨z,k,by omega,hz,by omega,fun hh => hsharp (by omega)⟩

theorem pure_above (hx : 0 < w 0) (hw : w 0 < w 1) (hu : w 1 ≤ 4*w 0)
    (hp : Level w P 18) : ∃ z : K, PureRow w P 18 z := by
  obtain ⟨z,k,hk,hz,ht,_⟩ := h.witness hx (by omega) hu hp
  have h₁ : k = 18 := by
    rcases hk with rfl|rfl|rfl <;> norm_num at ht <;> omega
  exact ⟨z,full_multiplicity ((top_of_mem hp h.vertex (by simp [wt_idx])).faceCol_ne hx.ne')
    (hp.faceCol_degree h.vertex hx (hx.trans hw)) (hz.trans h₁)⟩

theorem lower (hl : 1 ≤ l) (hu : l ≤ 4) (hp : Level (dir 1 l) P 18) :
    ∃ U V R', Data 8 U V R' f J ∧ Level (dir 1 1) U 18 := by
  induction l,hl using Nat.le_induction generalizing P Q R with
  | base => exact ⟨P,Q,R,h,by simpa using hp⟩
  | succ r hr ih =>
    obtain ⟨z,hz⟩ := h.pure_above (by simp) (by rw [dir_zero,dir_one]; omega)
      (by rw [dir_zero,dir_one]; omega) hp
    obtain ⟨hb,hm⟩ := hz.translate hp (by simp) (n := r+1) (by simp)
    obtain ⟨S,hh⟩ := h.shear (by omega) hu z
    refine ih hh (by omega) (advance hb hm (by decide) (by simp) rfl (by simp) ?_)
    intro u t hu' ht h₁
    apply hh.pure_above _ _ _ h₁
    · simp [blend]; omega
    · simp only [blend,dir_zero,dir_one,Nat.cast_add,Nat.cast_one]
      nlinarith
    · simp only [blend,dir_zero,dir_one,Nat.cast_add,Nat.cast_one]
      nlinarith

theorem no_twelve (hw : 0 < w 1) (hx : w 1 < w 0) (hu : w 0 < 3*w 1)
    (hp : Level w P 18) (z : K) : (faceCol w (18*w 1) P).rootMultiplicity z ≠ 12 := by
  have hg := faceCol_gaps hw hx (18*w 1) P
  have hd := hp.faceCol_degree h.vertex (hw.trans hx) hw
  norm_num at hd
  intro he
  by_cases hz : z = 0
  · subst z
    have ht : Top w P (18*w 1) := top_of_mem hp h.vertex (by simp [wt_idx])
    obtain ⟨v,_,hv,hv'⟩ := hg.order_at_zero (ht.faceCol_ne (hw.trans hx).ne') (by omega)
    have := h.outer.2 hw (hw.trans hx).ne' (by omega) ht v
    omega
  · have := hg.order_bound hz
    omega

theorem half (hp : Level (dir 1 1) P 18) (hm : MonoRow (dir 1 1) P 18) :
    Level (dir 2 1) P 18 := by
  have hh := (hm.top (dir 2 1)).bound
  rw [wt_idx,Nat.cast_zero,zero_mul,zero_add] at hh
  by_contra hn
  obtain ⟨u,t,hu,ht,hb,d,hd,hlt⟩ := hp.next hh hn
  let v := blend (dir 1 1) (dir 2 1) u t
  have hx : v 0 = u+2*t := by simp [v,blend]; ring
  have hy : v 1 = u+t := by simp [v,blend]
  rw [show u*(↑(18:ℕ)*dir 1 1 1)+t*(↑(18:ℕ)*dir 2 1 1) =
      ↑(18:ℕ)*v 1 by rw [hy]; simp; ring] at hb hd
  obtain ⟨z,k,hk,hz,hwt,_⟩ := h.witness (by omega) (by omega) (by omega) (w := v) hb
  have he : k = 18 := by
    have := h.no_twelve (w := v) (by omega) (by omega) (by omega) hb z
    rcases hk with rfl|rfl|rfl <;> norm_num at hwt <;> omega
  have hn' : ¬ v 0 ∣ v 1 := fun hdiv => by
    have := Int.le_of_dvd (show 0 < v 1 by omega) hdiv
    omega
  change Level v P 18 at hb
  have hpure : PureRow v P 18 z :=
    full_multiplicity ((top_of_mem hb h.vertex (by simp [wt_idx])).faceCol_ne (by omega))
      (hb.faceCol_degree h.vertex (by omega) (by omega)) (hz.trans he)
  have hc : PureCorner v P 0 18 z := by simpa [PureCorner,PureRow,wt_idx] using hpure
  have hm' : MonoRow v P 18 := by
    simpa [MonoCorner,MonoRow,wt_idx] using hc.trivial (by decide) hn' (by omega)
  rw [hm'.eq hd,wt_idx,Nat.cast_zero,zero_mul,zero_add] at hlt
  exact lt_irrefl _ hlt

end Data
end J2.NinetyNine
