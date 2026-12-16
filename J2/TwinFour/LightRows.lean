module

public import J2.TwinFour.Heavy
public import J2.Light.Pair
public import J2.Light.Lift

/-! # Recovering the exact light rows of orders eight and twelve -/

@[expose] public section
noncomputable section
namespace J2.TwinFour
open Polynomial Residue TwoRoots

variable {K : Type*} [Field K] {P Q T U V W A B L M N : Plane K}
    {a b s t c d e l p r J : K} {f g h G : K[X]} {i j k m n : ℕ}
    {σ τ : Plane K →+* RatPlane K}

namespace Atlas
variable (q : Atlas K)

def localForm (n : ℕ) (P : Plane K) := reindex (inward 2 1) (-↑(14*n:ℕ)) 1 P

theorem read_row {a b : ℕ} (hp : Bound (inward a b) P (-↑k))
    (hb : 0 < b) (he : b*i+a*j = k) :
    (border (reindex (inward a b) (-↑k) 1 P)).coeff j = entry P i j := by
  rw [border_coeff,← entry,← entry_zoom a hb P i j,zoom_eq hp,he,entry_row,border_coeff,entry]

theorem outer_row (hp : Bound (inward 3 2) P (-↑(27*n:ℕ)))
    (hm : Bound (inward 2 1) P (-↑(14*n:ℕ))) :
    (border (localForm n P)).natDegree ≤ n ∧
    (border (localForm n P)).coeff n =
      (border (reindex (inward 3 2) (-↑(27*n:ℕ)) 1 P)).coeff n := by
  constructor
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [border_coeff,← entry]
    by_contra hn
    obtain ⟨d,hd,he⟩ := reindex_hit (P := P) (MvPolynomial.mem_support_iff.mpr hn)
    have hv := hp d hd
    have hw := hm d hd
    rw [wt_inward] at hv hw
    simp only [idx_eq_iff,wt_inward] at he
    omega
  exact (read_row (a := 2) (b := 1) (i := 12*n) hm (by decide) (by omega)).trans
    (read_row (a := 3) (b := 2) hp (by decide) (by omega)).symm

theorem outer_degree (ha : a ≠ 0) (hc : c ≠ 0)
    (hp : Bound (inward 3 2) P (-↑(27*n:ℕ)))
    (hm : Bound (inward 2 1) P (-↑(14*n:ℕ)))
    (he : border (reindex (inward 3 2) (-↑(27*n:ℕ)) 1 P) = C c*parent a^n) :
    (border (localForm n P)).natDegree = n := by
  obtain ⟨hd,hb⟩ := outer_row hp hm
  refine le_antisymm hd (le_natDegree_of_ne_zero ?_)
  have ht := coeff_X_pow_mul (((X^2-C (a^2))^4)^n) n 0
  rw [zero_add] at ht
  rw [hb,he,coeff_C_mul,parent,mul_pow,ht,coeff_zero_eq_eval_zero]
  simp [ha,hc]

theorem first_low (h : Site P Q a t) : Bound (inward 2 1) P (-28) := by
  have hv : entry P 27 0 = 0 := by
    have he := read_row (a := 3) (b := 2) (i := 27) (j := 0) (k := 54)
      h.tie.first (by decide) (by decide)
    change (border (Cluster.focus 3 2 18 P)).coeff 0 = _ at he
    rw [← he,h.first,coeff_zero_eq_eval_zero]
    simp [parent]
  intro d hd
  have hh := h.tie.first d hd
  rw [wt_inward] at hh ⊢
  by_contra! hn
  have he : d = idx 27 0 := exp_ext (by rw [idx_left];omega) (by rw [idx_right];omega)
  rw [he] at hd
  exact MvPolynomial.mem_support_iff.mp hd hv

theorem light_relation {E F : ℤ} (hj : localJac E F P Q = MvPolynomial.C J*x K^i)
    (hi : 0 < i) : RowRel E F (border P) (border Q) := by
  have he := congrArg border hj
  rw [border_localJac,map_mul,map_pow,border_x,zero_pow hi.ne',mul_zero] at he
  unfold RowRel
  linear_combination he

theorem second_low [CharZero K] (h : Site P Q a t)
    (hd : (border (localForm 2 P)).natDegree = 2)
    (hj : localJac 36 54 P Q = MvPolynomial.C J*x K^85) :
    Bound (inward 2 1) Q (-42) := by
  have ht : Bound (inward 2 1) Q (-41) := by
    intro d hd
    have hh := h.tie.second d hd
    rw [wt_inward] at hh ⊢
    omega
  have he := inward_source (first_low h) ht hj
  norm_num at he
  have hr := light_relation he (by decide)
  have hb : border (reindex (inward 2 1) (-41) 1 Q) = 0 := by
    by_contra hn
    have hv := hr.degrees (by decide) (ne_zero_of_natDegree_gt (hd ▸ (by decide : 0 < 2))) hn
      (by change 0 < (border (localForm 2 P)).natDegree;omega)
    change (8:ℤ)*_ = 13*↑(border (localForm 2 P)).natDegree at hv
    omega
  intro d hd
  have hh := ht d hd
  rw [wt_inward] at hh ⊢
  by_contra! hn
  have hf := read_row (a := 2) (b := 1) (i := d 0) (j := d 1) (k := 41)
    ht (by decide) (by omega)
  change (border (reindex (inward 2 1) (-41) 1 Q)).coeff _ = _ at hf
  rw [hb,coeff_zero,entry,idx_eta] at hf
  exact MvPolynomial.mem_support_iff.mp hd hf.symm

def row (n : ℕ) (P : Plane K) := localForm n (frame q.z q.l P)

structure LightRows (P Q : Plane K) (J : K) : Prop where
  left : Bound (inward 2 1) (frame q.z q.l P) (-28)
  right : Bound (inward 2 1) (frame q.z q.l Q) (-42)
  first : (border (q.row 2 P)).natDegree = 2
  second : (border (q.row 3 Q)).natDegree = 3
  equation : localJac 8 12 (q.row 2 P) (q.row 3 Q) = MvPolynomial.C J*x K^17
  jn : J ≠ 0

variable {q} [CharZero K]

theorem Sector.rows (h : q.Sector P Q f J) : q.LightRows P Q J := by
  obtain ⟨hp,hq⟩ := columns h.toFace h.first_root h.second_root q.sep h.site
  have hj := frame_source h.toFace q.z q.l
  have hl := first_low h.site
  have hd := outer_degree (n := 2) q.an (pow_ne_zero 18 q.gap_ne) h.site.tie.first hl hp
  have hr := second_low h.site hd hj
  have he := outer_degree (n := 3) q.an (pow_ne_zero 27 q.gap_ne) h.site.tie.second hr hq
  refine ⟨hl,hr,hd,he,?_,h.jn⟩
  have hh := inward_source hl hr hj
  norm_num at hh
  exact hh

theorem LightRows.arc [IsAlgClosed K] (h : q.LightRows P Q J) :
    ∃ g : K[X], x K^8 ∣ subst (x K) (x K^4*y K+along g) (q.row 2 P) ∧
      x K^12 ∣ subst (x K) (x K^4*y K+along g) (q.row 3 Q) := by
  have hp := ne_zero_of_natDegree_gt (show 0 < (border (q.row 2 P)).natDegree by rw [h.first];decide)
  have hq := ne_zero_of_natDegree_gt (show 0 < (border (q.row 3 Q)).natDegree by rw [h.second];decide)
  have hr : RowRel (4*2) (4*3) (border (q.row 2 P)) (border (q.row 3 Q)) :=
    light_relation h.equation (by decide)
  obtain ⟨z,c,hc,he⟩ := (hr.cancel (t := 4) (A := 2) (B := 3) (by decide)).pure
    (m := 2) (n := 3) (by decide) hp hq h.first (by decide)
  have hz : (border (q.row 2 P)).rootMultiplicity z = 2 := by
    rw [he] at hp ⊢
    rw [rootMultiplicity_mul hp,rootMultiplicity_eq_zero (by simp [IsRoot,hc]),
      order_pow (X_sub_C_ne_zero _),rootMultiplicity_X_sub_C_self]
  obtain ⟨g,_,hl,hh⟩ := Light.unit_arc (E := 8) (F := 12) (a := 4) (c := 3)
    (row_center_starts hp hz) (by decide) rfl (by decide)
    (h.equation.trans (mul_comm _ _)) (by simpa using h.jn) (by decide +kernel)
  refine ⟨g,?_,?_⟩
  · simpa only [subst_subst,map_add,subst_along,subst_y,subst_x] using
      (hl.subst_dvd (dvd_refl (x K)) (dvd_mul_right (x K^4) (y K)))
  simpa only [subst_subst,map_add,subst_along,subst_y,subst_x] using
    (hh.subst_dvd (dvd_refl (x K)) (dvd_mul_right (x K^4) (y K)))

end Atlas

end J2.TwinFour
