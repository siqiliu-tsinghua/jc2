module

public import J2.FourSix.Frame

/-! # Commuting layers above the first split force horizontal stride 26 -/

@[expose] public section
noncomputable section
namespace J2.FourSix
open Polynomial Residue

variable {K : Type*} [Field K] {P Q U V T R : Plane K} {z b J : K} {f g : K[X]}
  {m n q : ℕ}
  {E A B a d : ℤ}

/-- The equation for a residual after removal of q powers of the cover coordinate. -/
def Flux (P Q U : Plane K) (q : ℕ) (J : K) : Prop :=
  localJac 52 (156-q) P U = MvPolynomial.C (2*J)*x K^(121-q)*Q

theorem profile_degree (h : Layer a 1 E U A g) : A+a*g.natDegree ≤ E := by
  have ht := profile_top (homogeneous_face _ _ _) (by decide : (1:Fin 2) ≠ 0)
    (by rw [inward_zero]; decide) h.top.ne
  obtain ⟨i,hi,he⟩ := ht.realized
  have hw := (mem_face_iff.mp hi).2
  rw [wt_inward,one_mul,one_mul] at hw
  rw [wt_axis,show profile 1 _ = g from h.row] at he
  rw [← he]
  omega

theorem Flux.shear (h : Flux P Q T q J) (i : ℕ) (z : K) :
    Flux (subst (x K) (shiftY i z) P) (subst (x K) (shiftY i z) Q)
      (subst (x K) (shiftY i z) T) q J := by
  unfold Flux at *
  rw [localJac_subst_y,h]
  simp [shiftY,x,y]

theorem Flux.push (h : Flux P Q T q J) (path : Shifts 2 3 9 6 P Q U V) :
    ∃ R, border R = border T ∧ Flux U V R q J := by
  induction path with
  | refl => exact ⟨T,rfl,h⟩
  | @push _ _ _ i z _ t _ _ _ ih =>
    obtain ⟨R,he,hh⟩ := ih
    exact ⟨_,(border_shear R t.ap z).trans he,hh.shear i z⟩

theorem Flux.rel (h : Flux P Q T q J) (hp : Layer a 1 52 P A f)
    (ht : Layer a 1 (156-q) T B g) (hv : Bound (inward a 1) Q d)
    (hlt : d+87 < A+B+a) (hq : q ≤ 121) : RowRel A B f g := by
  have hb := (((bound_x K (inward a 1)).pow (121-q)).C_mul (2*J)).mul hv
  rw [inward_zero,Nat.cast_sub hq] at hb
  have he := hp.bracket ht
  unfold Flux at h
  rw [h,hb.face_zero (by omega),map_zero,mul_zero,sub_eq_zero] at he
  exact he

theorem Flux.horizontal (h : Flux P Q T q J) (hp : border P = f^2) (hf : f ≠ 0)
    (hn : border T ≠ 0) (hq : q < 121) : RowRel 52 (156-q) (f^2) (border T) :=
  h.rel (layer_border hp (pow_ne_zero 2 hf) _) (layer_border rfl hn _) (bound_horizontal Q)
    (by omega) hq.le

variable [CharZero K]

/-- The first split has weight 24, and any commuting leading row has
    degree exactly the order at its parent. One triple child already
    cuts the horizontal progression down by a factor two. -/
theorem at_fork {H : Plane K} {w v : K} (h : Fork P Q H w v)
    (j : Flux P Q U q J) (hu : Starts U m)
    (hm : 52*(m:ℤ) = (156-q)*12) (hq : q < 117) : 26 ∣ q := by
  obtain ⟨B,g,hg⟩ := layer_exists 2 1 (156-(q:ℤ)) hu.nonzero
  have hi := hg.top.bound _ hu.mem
  rw [wt_inward,idx_left,idx_right] at hi
  have hp : Layer 2 1 52 P 28 (col (front P 12 2 1)) :=
    h.cut.layer h.base.first h.tie.first
  have he := j.rel hp hg (d := -36) h.tie.second (by omega) (by omega)
  have hdeg : (col (front P 12 2 1)).natDegree = 12 := by
    obtain ⟨α,_,hα,_,h₁,_⟩ := h.split.powers
    rw [h₁,map_mul,col_C,map_pow,natDegree_C_mul hα,natDegree_pow,h.split.degree h.tie.bp]
  have hord : (col (front P 12 2 1)).rootMultiplicity w = 6 := by
    obtain ⟨α,_,hα,_,h₁,_⟩ := h.split.powers
    rw [h₁,map_mul,col_C,map_pow,rootMultiplicity_mul
      (mul_ne_zero (C_ne_zero.mpr hα) (pow_ne_zero _ (h.split.col_ne h.tie.bp))),
      rootMultiplicity_C,order_pow (h.split.col_ne h.tie.bp),h.left]
  have hd := he.degrees (by decide) (hp.ne (by decide)) (hg.ne (by decide)) (by omega)
  have ho := he.orders (by decide) (hp.ne (by decide)) (hg.ne (by decide)) (by omega) w
  rw [hdeg] at hd
  rw [hord] at ho
  have := profile_degree hg
  omega

variable [IsAlgClosed K]

theorem Frame.stride (h : Frame P Q f b J) (j : Flux P Q T q J)
    (ht : border T ≠ 0) (hq : q < 117) : 26 ∣ q := by
  obtain ⟨z,_,h₆⟩ := h.center_exists
  have hn := h.face.monic.ne_zero
  have h₁ := j.horizontal h.face.first hn ht (by omega)
  have hh := h₁.orders (by decide) (pow_ne_zero 2 hn) ht
    (by rw [natDegree_pow,h.face.degree]; decide) z
  rw [order_pow hn,h₆] at hh
  obtain ⟨U,V,H,w,v,path,s⟩ := fork (h.face.chart h₆ (by decide))
  have hj : Flux (center z P) (center z Q) (center z T) q J := by
    simpa only [shiftY,pow_zero,mul_one,center] using j.shear 0 z
  obtain ⟨R,hR,jR⟩ := hj.push path
  have hs := row_center_starts ht (z := z) rfl
  have ht' : Starts R ((border T).rootMultiplicity z) :=
    ⟨hR.trans_ne hs.ne,hR ▸ hs.ord⟩
  exact at_fork s jR ht' hh hq

omit [CharZero K] [IsAlgClosed K] in
theorem Flux.peel (h : Flux P Q (x K^q*T) 0 J) (hq : q ≤ 121) : Flux P Q T q J := by
  have ht := localJac_pad (T := 156) (F := 156-(q:ℤ)) (by omega) 52 P T
  rw [show (156-(156-(q:ℤ))).toNat = q by omega] at ht
  change localJac 52 156 P (x K^q*T) = MvPolynomial.C (2*J)*x K^121*Q at h
  rw [ht] at h
  apply mul_left_cancel₀ (pow_ne_zero q (show x K ≠ 0 from MvPolynomial.X_ne_zero _))
  rw [h,← mul_assoc,mul_left_comm,← pow_add,Nat.add_sub_of_le hq]

theorem Frame.advance (h : Frame P Q f b J) (hj : Flux P Q U 0 J)
    (hd : x K^m ∣ U) (hn : n ≤ 117) (hm : m ≤ n)
    (skip : ∀ i, m ≤ i → i < n → ¬ 26 ∣ i) : x K^n ∣ U := by
  induction n,hm using Nat.le_induction with
  | base => exact hd
  | succ i hi ih =>
    obtain ⟨T,hT⟩ := ih (by omega) (fun j hj h₁ => skip j hj (by omega))
    rw [hT] at hj ⊢
    have ht : border T = 0 := by
      by_contra ht
      exact skip i hi (by omega) (h.stride (hj.peel (by omega)) ht (by omega))
    rw [pow_succ]
    exact mul_dvd_mul_left _ (x_dvd ht)

omit [IsAlgClosed K] in
theorem Frame.scalar (h : Frame P Q f b J) (hj : Flux P Q (x K^q*T) 0 J)
    (hq : q < 121) (hn : 156 = q+26*n) :
    ∃ c : K, border T = C c * f^n := by
  by_cases ht : border T = 0
  · exact ⟨0,by rw [ht,map_zero,zero_mul]⟩
  have hf := h.face.monic.ne_zero
  have hh := (hj.peel hq.le).horizontal h.face.first hf ht hq
  have hr : RowRel 52 26 (f^2) f := by
    unfold RowRel
    rw [sq,derivative_mul]
    norm_num
    ring
  have hv := hr.pow n
  rw [show (n:ℤ)*26 = 156-q by omega] at hv
  obtain ⟨c,_,hc⟩ := hh.unique hv (by decide) (pow_ne_zero _ hf) ht (pow_ne_zero _ hf)
  exact ⟨c,hc⟩

end J2.FourSix
