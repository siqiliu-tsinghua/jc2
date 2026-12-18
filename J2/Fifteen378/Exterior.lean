module

public import J2.Fifteen378.Start
public import J2.Cluster.Adjacent

/-! # Transfer of exterior multiplicities to either ramified child

The first column forces factors of 14. Both possible children force
factors of 6, even on the side of negative second weight. Together these
make every exterior root have order 42, so polynomial shears suffice to
lower the exterior bound to 2.
-/

@[expose] public section
noncomputable section
namespace J2.Fifteen378
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H : Plane K} {f l₀ : K[X]}
    {J : K} {i j d e k : ℕ} {w : Weight} {L : ℤ}

open MvPolynomial in
private theorem shear (h : Top w P L) (hi : i*w 0 < w 1) (z : K) :
    let U := subst (x K) (shiftY i z) P
    Top w U L ∧ faceCol w L U = faceCol w L P := by
  have hx := bound_x K w
  have hy := bound_shiftY hi.le z
  have he : face w (w 1) (shiftY i z) = y K := by
    rw [shiftY,map_add,(isWeightedHomogeneous_X K w 1).weightedHomogeneousComponent_same,
      ((hx.pow i).C_mul z).face_zero hi,add_zero]
  have hf : face w L (subst (x K) (shiftY i z) P) = face w L P := by
    rw [h.bound.face_subst hx hy,he,(isWeightedHomogeneous_X K w 0).weightedHomogeneousComponent_same]
    simp
  exact ⟨⟨h.bound.subst hx hy,by rw [hf]; exact h.ne⟩,congrArg col hf⟩

variable [CharZero K] [IsAlgClosed K]

theorem Base.outer (h : Base P Q f J) :
    Guides P 84 Q 126 126 ∧ Orders P 84 126 6 := by
  have hf := pow_ne_zero 2 h.monic.ne_zero
  have hd : (f^2).natDegree = 42 := by rw [natDegree_pow,h.degree]
  have hm : (f^2).rootMultiplicity 0 = 30 := by rw [order_pow h.monic.ne_zero,h.mark]
  have ht : Tall P 84 6 (f^2) :=
    ⟨by decide,by decide,layer_border h.first hf _,
      not_full_of_order hf (by rw [hm]; decide) (by rw [hm,hd]; decide),by rw [hd]; decide⟩
  exact ht.outer (layer_border h.second (pow_ne_zero _ h.monic.ne_zero) 126)
    h.jn (by decide : ((204:ℕ):ℤ) = 84+126-6) h.equation


private theorem inner_orders (h : Base P Q f J) (s : Branching P Q H l₀ i j d e)
    (hw : 0 < w 0) (hw' : 2*w 0 < w 1) (ht : Top w P (42*w 1)) (z : K) :
    (6:ℤ) ∣ ((faceCol w (42*w 1) P).rootMultiplicity z:ℤ) := by
  obtain ⟨hm,hd,⟨α,ha,hp⟩,⟨β,hb,hq⟩⟩ := s.split.normalized s.tie
  have hn := mul_ne_zero (C_ne_zero.mpr ha) (pow_ne_zero 2 hm.ne_zero)
  have he : (C α * GD.unitLeading (col H)^2).natDegree = 30 := by
    rw [natDegree_C_mul ha,natDegree_pow,hd]
  have hh : Tall (focus i j (2*15) P) (↑(2*d:ℕ)) e (C α * GD.unitLeading (col H)^2) := by
    refine ⟨Nat.cast_pos.mpr (Nat.mul_pos (by decide) s.cut.dp),Nat.cast_pos.mpr s.cut.ep,
      layer_border hp hn _,?_,?_⟩
    · intro t
      rw [he,rootMultiplicity_mul hn,rootMultiplicity_C,order_pow hm.ne_zero,
        GD.unit_order (s.split.col_ne s.tie.bp)]
      have := s.proper t
      omega
    rw [he]
    rcases s.cases with ⟨_,_,rfl,rfl⟩|⟨_,_,rfl,rfl⟩ <;> decide
  obtain ⟨u,hu,hj⟩ := Cluster.source h.chart_zero s.tie s.cut
  have hs := (hh.right_orders (layer_border hq
    (mul_ne_zero (C_ne_zero.mpr hb) (pow_ne_zero 3 hm.ne_zero)) (↑(3*d:ℕ))) hu
    (by rw [Nat.cast_sub s.cut.bound,add_mul,Nat.cast_add]) hj).2
  obtain ⟨h₁,h₂⟩ := ht.focus_face hw.ne' s.tie.first s.tie.bp
  have hh' := (hs (by rw [dir_zero]; exact hw) (by
    rw [dir_zero]
    rcases s.cases with ⟨rfl,rfl,rfl,_⟩|⟨rfl,rfl,rfl,_⟩ <;> norm_num <;> omega) h₁ z).2
  rw [h₂] at hh'
  rcases s.cases with ⟨_,_,rfl,rfl⟩|⟨_,_,rfl,rfl⟩ <;> norm_num at hh' <;> omega

theorem Base.pure (h : Base P Q f J) (hw : 0 < w 0) (ha : 2*w 0 < w 1)
    (hp : Level w P 42) : ∃ z : K, PureRow w P 42 z := by
  have hy : 0 < w 1 := by omega
  have ht : Top w P (42*w 1) := top_of_mem hp h.vertex (by simp [wt_idx])
  have hn := ht.faceCol_ne hw.ne'
  have hd : (faceCol w (42*w 1) P).natDegree = 42 := hp.faceCol_degree h.vertex hw hy
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root _ (by
    rw [degree_eq_natDegree hn,hd]; simp)
  have ho := (h.outer.2 hy hw.ne' (by norm_num; omega) ht z).2
  obtain ⟨a,b,H,l,i,j,d,e,s⟩ := h.resolve
  obtain ⟨h₁,e₁⟩ := shear ht (by simp; omega : (↑(1:ℕ):ℤ)*w 0 < w 1) a
  obtain ⟨h₂,e₂⟩ := shear h₁ (by simpa using ha : (↑(2:ℕ):ℤ)*w 0 < w 1) b
  have hu := inner_orders (h.shifted a b) s hw ha h₂ z
  unfold Fifteen378.shifted at hu
  rw [e₂,e₁] at hu
  norm_num at ho
  have hh : 42 ∣ (faceCol w (42*w 1) P).rootMultiplicity z := by omega
  have ht' := Nat.le_of_dvd ((rootMultiplicity_pos hn).mpr hz) hh
  exact ⟨z,full_multiplicity hn hd (le_antisymm ((order_le_degree _ _).trans_eq hd) ht')⟩

theorem Base.lower (h : Base P Q f J) (hk : 2 ≤ k) (hp : Level (dir 1 k) P 42) :
    ∃ U V, Base U V f J ∧ Level (dir 1 2) U 42 := by
  induction k,hk using Nat.le_induction generalizing P Q with
  | base => exact ⟨P,Q,h,hp⟩
  | succ r hr ih =>
    obtain ⟨z,hz⟩ := h.pure (by simp) (by simp; omega) hp
    obtain ⟨hb,hm⟩ := hz.translate hp (by simp) (n := r+1) (by simp)
    have hh := h.shift (by omega : 0 < r+1) z
    refine ih hh (advance hb hm (by decide) (by simp) rfl (by simp) ?_)
    intro u t h₁ h₂ h₃
    apply hh.pure _ _ h₃
    · simp [blend]; omega
    · simp only [blend,dir_zero,dir_one,Nat.cast_add,Nat.cast_one]
      have hle : 2 ≤ (r:ℤ) := by omega
      nlinarith

end J2.Fifteen378
