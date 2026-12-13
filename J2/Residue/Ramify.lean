module

public import J2.Residue.Prepare
public import J2.Residue.Denominator
public import J2.Residue.Two

/-! # Finite residues under the ramified substitution X = tᵇ -/

@[expose] public section
noncomputable section
namespace J2.Residue
open Polynomial

variable {K : Type*} [Field K] {P Q B R : Plane K} {p : Polynomial K} {m i b N : ℕ} {v : K}

def ramify (b : ℕ) := zoom (K := K) 0 b

@[simp] theorem ramify_x (b : ℕ) : ramify b (x K) = x K^b := subst_x _ _
@[simp] theorem ramify_y (b : ℕ) : ramify b (y K) = y K := by
  rw [ramify,zoom,subst_y,pow_zero,one_mul]
@[simp] theorem ramify_C (b : ℕ) (v : K) : ramify b (MvPolynomial.C v) = MvPolynomial.C v :=
  subst_C _ _ _

theorem slice_ramify (b : ℕ) (P : Plane K) (j : ℕ) :
    slice (ramify b P) j = expand K b (slice P j) := by simp [ramify,slice_zoom]

theorem border_ramify (hb : 0 < b) (P : Plane K) :
    border (ramify b P) = border P := by
  ext j
  rw [← slice_border,← slice_border,slice_ramify,expand_eq_comp_X_pow,eval_comp,eval_pow,
    eval_X,zero_pow hb.ne']

theorem ramify_bound {a : ℤ} (h : Bound (axis 1) P a) (b : ℕ) :
    Bound (axis 1) (ramify b P) a :=
  horizontal_bound fun j hj => by rw [slice_ramify,h.slice_zero hj,map_zero]

theorem ramify_top (h : Top (axis 1) P m) (hb : 0 < b) :
    Top (axis 1) (ramify b P) m := by
  obtain ⟨d,hd,he⟩ := h.realized
  rw [wt_axis] at he
  apply top_of_mem (ramify_bound h.bound b) (m := idx (b*d 0) (d 1)) _ (by rw [wt_axis,idx_right,he])
  apply MvPolynomial.mem_support_iff.mpr
  change entry (zoom 0 b P) (b*d 0) (d 1) ≠ 0
  have hh := entry_zoom 0 hb P (d 0) (d 1)
  rw [zero_mul,add_zero] at hh
  rw [hh,entry,idx_eta]
  exact MvPolynomial.mem_support_iff.mp hd

theorem ramify_along (b : ℕ) (p : Polynomial K) :
    ramify b (along p) = along (expand K b p) := by
  apply slice_ext
  intro j
  rw [slice_ramify,slice_along,slice_along]
  split <;> simp

theorem Fraction.ramified (h : Fraction P Q m p R) (b : ℕ) :
    Fraction (ramify b P) (ramify b Q) m (expand K b p) (ramify b R) := by
  obtain ⟨L,hL⟩ := h.data
  exact ⟨ramify_bound h.low b,ramify b L,by rw [← ramify_along,← map_mul,hL,map_add,map_mul]⟩

theorem Piece.ramified (h : Piece P Q B R m N) (hb : 0 < b) :
    Piece (ramify b P) (ramify b Q) (ramify b B) (ramify b R) m (b*N) := by
  obtain ⟨V,H,Z,T,hc,hp,hq⟩ := h.data
  refine ⟨⟨ramify_bound h.monic.bound _,?_⟩,ramify_bound h.low _,
    ramify b V,ramify b H,ramify b Z,ramify b T,?_,?_,?_⟩
  · rw [slice_ramify,h.monic.top,map_one]
  · rwa [border_ramify hb,border_ramify hb]
  · rw [hp,map_add,map_mul,map_mul,map_pow,ramify_x,pow_mul]
  · rw [hq,map_add,map_add,map_mul,map_mul,map_mul,map_pow,ramify_x,pow_mul]

theorem AtIndex.unramify (h : AtIndex (ramify b P) (ramify b Q) m (b*N) (b*i) v)
    (hb : 0 < b) (hm : 0 < m) (hi : i < N)
    (hp : (border P).Monic) (hd : (border P).natDegree = m) :
    ∃ B R, Piece P Q B R m N ∧ border B = border P ∧ entry R i (m-1) = v := by
  obtain ⟨B,R,hw,ht⟩ := prepared hp hd hm (by omega : 0 < N) Q
  obtain ⟨D,S,hs,he⟩ := h
  have hv := hs.border_of_degree (Nat.mul_pos hb (by omega)) hp hd one_ne_zero
    (by rw [border_ramify hb,map_one,one_mul])
  have hx := x_dvd_entry ((hw.ramified hb).unique hs (by rw [hv,border_ramify hb,ht]))
    (Nat.mul_lt_mul_of_pos_left hi hb) (m-1)
  have hh := entry_zoom 0 hb R i (m-1)
  rw [zero_mul,add_zero] at hh
  rw [entry_sub,ramify,hh,he,sub_eq_zero] at hx
  exact ⟨B,R,hw,ht,hx⟩

theorem order_ramify (hb : 0 < b) (hp : p ≠ 0) :
    (expand K b p).rootMultiplicity 0 = b*p.rootMultiplicity 0 := by
  obtain ⟨g,hg,hn⟩ := order_factor hp 0
  rw [map_zero,sub_zero] at hg
  have h₁ : (expand K b g).eval 0 ≠ 0 := by
    rwa [expand_eq_comp_X_pow,eval_comp,eval_pow,eval_X,zero_pow hb.ne']
  conv_lhs => rw [hg,map_mul,map_pow,expand_X]
  rw [rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (pow_ne_zero b X_ne_zero))
      (show expand K b g ≠ 0 from fun e => h₁ (by simp [e]))),rootMultiplicity_eq_zero h₁,
    add_zero,← pow_mul,order_pow X_ne_zero,simple_order (f := (X:Polynomial K)) (by simp)
      (by simp),mul_one]

theorem Expansion.ramified_order {r d W : Polynomial K} {u : ℕ}
    (h : Expansion (expand K b r) (expand K b d) W u N) (hb : 0 < b) (hd : d ≠ 0)
    (hi : i < N) (hw : X^i ∣ W) (hn : W.coeff i ≠ 0) :
    r ≠ 0 ∧ b*d.rootMultiplicity 0+i ≤ b*r.rootMultiplicity 0+u := by
  obtain ⟨hr,he⟩ := h.order ((expand_ne_zero hb).mpr hd) hi hw hn
  have ht := (expand_ne_zero hb).mp hr
  rw [order_ramify hb hd,order_ramify hb ht] at he
  exact ⟨ht,he⟩

end J2.Residue
