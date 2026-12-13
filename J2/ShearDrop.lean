module

public import J2.Positive

/-! # Strict degree drop using the first positive edge -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2

variable {K : Type*} [Field K] {P Q : Plane K} {w : Weight} {a u : ℤ}
  {k i j : ℕ} {e : K}

theorem subst_x_zero_ne (h : subst (x K) 0 P ≠ 0) :
    ∃ m ∈ P.support, m 1 = 0 := by
  by_contra! hn
  apply h
  rw [P.as_sum,map_sum]
  apply Finset.sum_eq_zero
  intro m hm
  rw [monomial_pair,map_mul,map_mul,map_pow,map_pow,subst_y,zero_pow (hn m hm),mul_zero,mul_zero]

theorem wt_uniform (u : ℤ) (m : Exponent) :
    wt (dir u u) m = u * ((Finsupp.degree m : ℕ) : ℤ) := by
  rw [wt_dir,degree_pair,Nat.cast_add]
  ring

theorem top_uniform (hp : P ≠ 0) (hu : 0 < u) :
    Top (dir u u) P (u*P.totalDegree) := by
  obtain ⟨m,hm,he⟩ := (top_ordinary hp).realized
  rw [wt_ordinary] at he
  apply top_of_mem _ hm (by rw [wt_uniform,he])
  intro n hn
  rw [wt_uniform]
  exact mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (degree_mem hn)) hu.le

theorem Bound.uniform_degree {d : ℕ} (hp : Bound (dir u u) P (u*d)) (hu : 0 < u) :
    P.totalDegree ≤ d := by
  apply degree_bound
  intro m hm
  have he := hp m hm
  rw [wt_uniform] at he
  exact Int.ofNat_le.mp (le_of_mul_le_mul_left he hu)

theorem shear_bound (hy : w 0 < w 1) (hk : (k:ℤ)*w 0 = w 1) (e : K) :
    Bound (dir (w 0) (w 0)) (y K - C e * x K ^ k) (w 1) ∧
    face (dir (w 0) (w 0)) (w 1) (y K - C e * x K ^ k) = -(C e * x K ^ k) := by
  let v := dir (w 0) (w 0)
  have hy' : Bound v (y K) (w 0) := bound_y K v
  have hh : IsWeightedHomogeneous v (C e * x K^k) (w 1) := by
    have h := ((isWeightedHomogeneous_X K v 0).pow k).C_mul e
    rw [nsmul_eq_mul,show v 0 = w 0 from rfl,hk] at h
    exact h
  refine ⟨(hy'.mono hy.le).sub (bound_of_homogeneous hh),?_⟩
  rw [map_sub,hy'.face_zero hy,zero_sub,hh.weightedHomogeneousComponent_same]

theorem shear_le (hx : 0 < w 0) (hy : w 0 < w 1) (hk : (k:ℤ)*w 0 = w 1)
    (e : K) (h : Bound w P (w 0*P.totalDegree)) :
    (subst (x K) (y K - C e * x K ^ k) P).totalDegree ≤ P.totalDegree :=
  (h.subst (bound_x K (dir (w 0) (w 0))) (shear_bound hy hk e).1).uniform_degree hx

theorem shear_lt (hx : 0 < w 0) (hy : w 0 < w 1) (hk : (k:ℤ)*w 0 = w 1)
    (hp : Top w P (w 0*P.totalDegree))
    (hz : subst (x K) (-(C e * x K ^ k)) (face w (w 0*P.totalDegree) P) = 0) :
    (subst (x K) (y K - C e * x K ^ k) P).totalDegree < P.totalDegree := by
  refine lt_of_le_of_ne (shear_le hx hy hk e hp.bound) fun he => ?_
  have hn := (map_ne_zero_iff _ (auto_shear e k).1).mpr hp.nonzero
  have ht := top_uniform hn hx
  rw [he] at ht
  apply ht.ne
  obtain ⟨hb,hf⟩ := shear_bound hy hk e
  let v := dir (w 0) (w 0)
  rw [hp.bound.face_subst (bound_x K v) hb, hf, show face v (w 0) (x K) = x K from
    (isWeightedHomogeneous_X K v 0).weightedHomogeneousComponent_same]
  exact hz

theorem MonoAt.top_axis (h : MonoAt P i j) : Top (axis 1) P j := by
  simpa using h.top (axis 1)

variable [CharZero K]

theorem Keller.first_edge (h : Keller P Q) (hn : ¬ IsAuto P Q)
    (hm : MonoAt (leading P) i j) (hx : ¬Bound (axis 1) P j) :
    j = 0 ∧ ∃ (k : ℕ) (e : K), 1 < k ∧ e ≠ 0 ∧
      (subst (x K) (y K - C e * x K ^ k) P).totalDegree < P.totalDegree ∧
      (subst (x K) (y K - C e * x K ^ k) Q).totalDegree ≤ Q.totalDegree := by
  obtain ⟨u,t,hu,ht,hbp,m,hmem,hlt⟩ :=
    (ordinary_bound P).next hm.top_axis.bound hx
  let z := blend ordinary (axis 1) u t
  have hu' : 0 < z 0 := by simpa [z,blend,ordinary,axis] using hu
  have hz : z 0 < z 1 := by simp [z,blend,ordinary,axis,ht]
  have hp := hm.top_axis.to_blend hbp
  have hw : Wide (face z (u*P.totalDegree+t*j) P) := by
    obtain ⟨hi,he⟩ := mem_face_iff.mp hm.mem
    refine ⟨m,hmem,idx i j,mem_face_iff.mpr ⟨hi,?_⟩,?_⟩
    · rw [show z = _ from rfl,wt_blend,he,wt_axis,idx_right]
    · intro h₀
      rw [h₀,wt_axis,idx_right] at hlt
      exact lt_irrefl _ hlt
  have ha := hu'.trans_le (h.axis_le hn hp.bound 0 hu')
  have aux := h.aux hp ha (by change 0 ≤ z 0 + z 1; omega)
  obtain ⟨k,e,hk,hkw,he,hx0,hxz⟩ := positive_edge hu' hz (homogeneous_face _ _ _) hw aux
  obtain ⟨n,hn',hny⟩ := subst_x_zero_ne hx0
  obtain ⟨hns,hen⟩ := mem_face_iff.mp hn'
  have hj : j = 0 := by
    rw [wt_blend,wt_ordinary,wt_axis,hny,Nat.cast_zero,mul_zero,add_zero] at hen
    have hle := mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (degree_mem hns)) hu.le
    by_contra hne
    have hpos := mul_pos ht (show (0:ℤ) < j by omega)
    omega
  refine ⟨hj,k,e,hk,he,?_,?_⟩
  · have heq : u*P.totalDegree+t*j = z 0 * P.totalDegree := by simp [z,blend,ordinary,axis,hj]
    rw [heq] at hp hxz
    exact shear_lt hu' hz hkw hp hxz
  · obtain ⟨c,hq⟩ := top_exists z (nonzero_of_jac_ne h.jac_ne)
    have her := h.ratio hn hp hq hu' h.pos_right (Nat.mul_comm Q.totalDegree P.totalDegree)
    have heq : c = z 0 * Q.totalDegree := by
      apply mul_left_cancel₀ (show (P.totalDegree:ℤ) ≠ 0 from
        Nat.cast_ne_zero.mpr h.pos_left.ne')
      rw [← her,hj,Nat.cast_zero,mul_zero,add_zero,show z 0 = u by simp [z,blend,ordinary,axis]]
      ring
    rw [heq] at hq
    exact shear_le hu' hz hkw e hq.bound

theorem MinBad.horizontal (h : MinBad P Q) (hm : MonoAt (leading P) i j) :
    Top (axis 1) P j := by
  have hb : Bound (axis 1) P j := by
    by_contra hn
    obtain ⟨_,k,e,_,_,hlt,hle⟩ := h.keller.first_edge h.bad hm hn
    have hd := h.change (keller_of_jac_one (jac_shear e k)) (auto_shear e k) hlt.le hle
    exact hlt.ne hd.2.1
  exact top_of_mem hb (mem_face_iff.mp hm.mem).1 (by rw [wt_axis,idx_right])

theorem MinBad.horizontal_right (h : MinBad P Q) (hm : MonoAt (leading Q) i j) :
    Top (axis 1) Q j := by
  have hb : Bound (axis 1) Q j := by
    by_contra hn
    obtain ⟨_,k,e,_,_,hlt,hle⟩ :=
      h.keller.swap.first_edge (mt (isAuto_swap _ _).mp h.bad) hm hn
    have hd := h.change (keller_of_jac_one (jac_shear e k)) (auto_shear e k) hle hlt.le
    exact hlt.ne hd.2.2
  exact top_of_mem hb (mem_face_iff.mp hm.mem).1 (by rw [wt_axis,idx_right])

variable {r s A B : ℕ}

theorem Normal.pos (h : Normal P Q r s A B) : 0 < B := by
  have hn := h.minimal
  have hb := hn.keller.axis_le hn.bad (hn.horizontal h.left).bound 1 (by simp)
  rw [axis_self] at hb
  by_contra! he
  simp [Nat.eq_zero_of_le_zero he] at hb

theorem Normal.three_le (h : Normal P Q r s A B) : 3 ≤ A+B := by
  have := h.gt
  have := h.pos
  omega

theorem MinBad.gcd_three_le [IsAlgClosed K] (h : MinBad P Q) :
    3 ≤ P.totalDegree.gcd Q.totalDegree := by
  obtain ⟨P',Q',r,s,A,B,hn,hp,hq⟩ := h.normal
  rw [← hp,← hq,← hn.data.gcd_eq]
  exact hn.three_le

theorem DegreeData.three_le {m d g : ℕ} (hd : DegreeData m d g r s) : 3 ≤ s := by
  have := hd.one_lt
  have := hd.lt
  omega

theorem jc2_le_8 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] :
    JC₂ 8 K := by
  apply jc2_of_no_minBad
  intro P Q h hdeg
  obtain ⟨g,r,s,hd⟩ := h.data
  have hg := h.gcd_three_le
  rw [← hd.gcd_eq] at hg
  have hge := Nat.mul_le_mul hd.three_le hg
  rw [hd.right] at hdeg
  omega

end J2
