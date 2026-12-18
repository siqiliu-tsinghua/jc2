module

public import J2.Twelve378.Start
public import J2.Cluster.Adjacent
public import J2.Local.Outward

/-! # Exterior orders from the parent and the two possible children -/

@[expose] public section
noncomputable section
namespace J2.Twelve378
open Polynomial Poles Residue
open scoped Classical

open Cluster

variable {K : Type*} [Field K] {P Q H U V R : Plane K} {f g L : K[X]}
    {a b z t u v J α β : K} {i j k l e m n N : ℕ}
variable {w : Weight} {A : ℤ}

open MvPolynomial in
private theorem transfer_face (h : Top w P A) (hw : 0 < w 0) (hu : 3*w 0 < w 1)
    (path : Shifts 2 3 6 12 P Q U V) (t : Tie U V 2 3 12 i j) (hi : i ≤ 4*j) :
    Top w U A ∧ faceCol w A U = faceCol w A P := by
  induction path generalizing i j with
  | refl => exact ⟨h,rfl⟩
  | @push U V H n z _ s _ g hg ih =>
    have hl := g.after s hg t
    rw [mul_comm] at hl
    have hn := Nat.lt_of_mul_lt_mul_right (hl.trans_le hi)
    obtain ⟨ht,he⟩ := ih s (by omega)
    have hv : (n:ℤ)*w 0 < w 1 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by omega) hw.le) hu
    have hx := bound_x K w
    have hy := bound_shiftY hv.le z
    have hf : face w A (subst (x K) (shiftY n z) U) = face w A U := by
      rw [ht.bound.face_subst hx hy,(isWeightedHomogeneous_X K w 0).weightedHomogeneousComponent_same,
        shiftY,map_add,(isWeightedHomogeneous_X K w 1).weightedHomogeneousComponent_same,
        ((hx.pow n).C_mul z).face_zero hv,add_zero]
      simp
    exact ⟨⟨ht.bound.subst hx hy,by rw [hf]; exact ht.ne⟩,(congrArg col hf).trans he⟩

variable [CharZero K] [IsAlgClosed K]

theorem Base.outer (h : Base P Q f J) :
    Guides P 84 Q 126 126 ∧ Orders P 84 126 6 := by
  have hf := pow_ne_zero 2 h.monic.ne_zero
  have hd : (f^2).natDegree = 42 := by rw [natDegree_pow,h.degree]
  have hm : (f^2).rootMultiplicity 0 = 24 := by rw [order_pow h.monic.ne_zero,h.mark]
  have ht : Tall P 84 6 (f^2) :=
    ⟨by decide,by decide,layer_border h.first hf _,
      not_full_of_order hf (by rw [hm]; decide) (by rw [hm,hd]; decide),by rw [hd]; decide⟩
  exact ht.outer (layer_border h.second (pow_ne_zero _ h.monic.ne_zero) 126)
    h.jn (by decide : ((204:ℕ):ℤ) = 84+126-6) h.equation

private theorem Opening.orders (s : Opening P Q U V H L i j e k)
    (hw : 0 < w 0) (hu : 3*w 0 < w 1) (ht : Top w P (42*w 1)) (z : K) :
    (3:ℤ) ∣ ((faceCol w (42*w 1) P).rootMultiplicity z:ℤ) := by
  have hx : i ≤ 4*j ∧ 0 < k ∧ k < 12 ∧ 8 ≤ e := by
    rcases s.options with ho|ho <;> omega
  obtain ⟨hm,hd,⟨α,ha,hp⟩,⟨β,hb,hq⟩⟩ := s.split.normalized s.tie
  have hn := mul_ne_zero (C_ne_zero.mpr ha) (pow_ne_zero 2 hm.ne_zero)
  have he : (C α * GD.unitLeading (col H)^2).natDegree = 24 := by
    rw [natDegree_C_mul ha,natDegree_pow,hd]
  have hz : (C α * GD.unitLeading (col H)^2).rootMultiplicity 0 = 2*k := by
    rw [rootMultiplicity_mul hn,rootMultiplicity_C,order_pow hm.ne_zero,s.orbits.order_zero,zero_add]
  have hh : Tall (focus i j 24 U) 12 e (C α * GD.unitLeading (col H)^2) := by
    refine ⟨by decide,by omega,layer_border hp hn _,not_full_of_order hn
      (by rw [hz]; omega) (by rw [hz,he]; omega),?_⟩
    rw [he]
    omega
  obtain ⟨u,hn,hj⟩ := Cluster.source s.chart s.tie s.cut
  have hs := (hh.right_orders (layer_border hq
    (mul_ne_zero (C_ne_zero.mpr hb) (pow_ne_zero 3 hm.ne_zero)) 18) hn
    (by rw [Nat.cast_sub s.cut.bound]; norm_num) hj).2
  obtain ⟨ht',hf⟩ := transfer_face ht hw hu s.path s.tie hx.1
  obtain ⟨ht'',hf'⟩ := ht'.focus_face hw.ne' s.tie.first s.tie.bp
  have hv := (hs (by rw [dir_zero]; exact hw) (by
    rw [dir_zero]
    rcases s.options with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩ <;> norm_num <;> omega) ht'' z).2
  rw [hf',hf] at hv
  rcases s.options with ⟨_,_,rfl,_⟩|⟨_,_,rfl,_⟩ <;> norm_num at hv <;> omega

theorem Base.pure (h : Base P Q f J) (hw : 0 < w 0) (hu : 3*w 0 < w 1)
    (hp : Level w P 42) : ∃ z : K, PureRow w P 42 z := by
  have hy : 0 < w 1 := by omega
  have ht : Top w P (42*w 1) := top_of_mem hp h.vertex (by simp [wt_idx])
  have hn := ht.faceCol_ne hw.ne'
  have hd : (faceCol w (42*w 1) P).natDegree = 42 := hp.faceCol_degree h.vertex hw hy
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root _ (by rw [degree_eq_natDegree hn,hd]; simp)
  have ho := (h.outer.2 hy hw.ne' (by norm_num; omega) ht z).2
  obtain ⟨_,_,_,_,_,_,_,_,s⟩ := h.resolve
  have hv := s.orders hw hu ht z
  norm_num at ho
  have hh : 42 ∣ (faceCol w (42*w 1) P).rootMultiplicity z := by omega
  have hl := Nat.le_of_dvd ((rootMultiplicity_pos hn).mpr hz) hh
  exact ⟨z,full_multiplicity hn hd (le_antisymm ((order_le_degree _ _).trans_eq hd) hl)⟩

theorem Base.lower (h : Base P Q f J) (hk : 3 ≤ k) (hp : Level (dir 1 k) P 42) :
    ∃ U V, Base U V f J ∧ Level (dir 1 3) U 42 := by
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
      have hle : 3 ≤ (r:ℤ) := by omega
      nlinarith

end J2.Twelve378
