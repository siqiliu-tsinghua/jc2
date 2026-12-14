module

public import J2.Poles.NestedSplit
public import J2.Residue.ReadZoom

/-! # Exterior faces and shears across one integral step -/

@[expose] public section
noncomputable section
namespace J2.UnitGap
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v : K} {i j k l m n d N : ℕ} {w : Weight} {L : ℤ}

theorem outer_face (h : Bound (inward 1 1) P (-(k:ℤ))) (hx : w 0 ≠ 0)
    (ht : Top w P L) :
    let v := dir (w 0) (w 1-w 0)
    Top v (focus 1 1 k P) (L-w 0*k) ∧
    faceCol v (L-w 0*k) (focus 1 1 k P) = faceCol w L P := by
  let v := dir (w 0) (w 1-w 0)
  have hw (d : Exponent) (hd : d ∈ P.support) :
      wt v (idx (-((↑(1:ℕ):ℤ)*k)-wt (inward (↑(1:ℕ)) (↑(1:ℕ))) d).toNat (d 1)) =
        wt w d-w 0*k := by
    simp only [Nat.cast_one,one_mul]
    rw [wt_dir,idx_left,idx_right,
      Int.toNat_of_nonneg (sub_nonneg.mpr (h d hd)),wt_inward,wt_pair]
    ring
  have he : faceCol v (L-w 0*k) (focus 1 1 k P) = faceCol w L P := by
    rw [faceCol,faceCol,focus,P.as_sum,map_sum,map_sum,map_sum,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro d hd
    simp only [reindex_monomial,face_monomial,hw _ hd,sub_left_inj]
    split
    · simp [monomial_pair]
    · rfl
  refine ⟨⟨?_,?_⟩,he⟩
  · intro d hd
    obtain ⟨u,hu,rfl⟩ := reindex_hit hd
    rw [hw _ hu]
    exact sub_le_sub (ht.bound _ hu) le_rfl
  intro hz
  exact ht.faceCol_ne hx (by rw [← he,faceCol,hz,map_zero])

theorem focus_shear (h : Bound (inward 1 1) P (-(k:ℤ))) (i : ℕ) (u : K) :
    focus 1 1 k (subst (x K) (shiftY (i+1) u) P) =
      subst (x K) (shiftY i u) (focus 1 1 k P) := by
  have hh := child_shift (a := 1) (z := 0) h i u
  simpa [child,center] using hh

theorem unit_zoom (h : Bound (inward 1 1) P (-(k:ℤ))) :
    zoom 1 1 P = x K^k*focus 1 1 k P := by
  simpa only [focus,Nat.cast_one,one_mul] using
    (zoom_eq (a := 1) (b := 1) (m := k) (P := P) (by simpa using h))

/-- Keep a pair of columns while removing the integral upper slopes. The
purity criterion can combine information from more than one chart. -/
theorem lower [CharZero K] {A : Plane K → Plane K → Prop}
    (hm : 0 < m) (h : A P Q)
    (hs : ∀ {U V : Plane K} {i : ℕ} (u : K), 1 < i → A U V →
      A (subst (x K) (shiftY i u) U) (subst (x K) (shiftY i u) V))
    (hp : ∀ {U V : Plane K} {w : Weight}, A U V → 0 < w 0 → w 0 < w 1 →
      Level w U m → ∃ u : K, PureRow w U m u)
    (hl : 1 ≤ l) (ht : Level (dir 1 l) P m) :
    ∃ U V, A U V ∧ Level (dir 1 1) U m := by
  induction l,hl using Nat.le_induction generalizing P Q with
  | base => exact ⟨P,Q,h,by simpa using ht⟩
  | succ r hr ih =>
    obtain ⟨u,hu⟩ := hp h (by simp) (by rw [dir_zero,dir_one]; omega) ht
    obtain ⟨hb,he⟩ := hu.translate ht (by simp) (n := r+1) (by simp)
    have hh := hs u (show 1 < r+1 by omega) h
    refine ih hh (advance hb he hm (by simp) rfl (by simp) ?_)
    intro a b ha hb ht
    apply hp hh _ _ ht
    · simp [blend]; omega
    · simp only [blend,dir_zero,dir_one,Nat.cast_add,Nat.cast_one]
      nlinarith

end J2.UnitGap
