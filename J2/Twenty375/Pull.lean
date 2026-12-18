module

public import J2.Twenty375.Top
public import J2.Twenty375.Marked

/-! # Pulling a finite lift back across the integral split -/

@[expose] public section
noncomputable section
namespace J2.Twenty375
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v u γ α β x₀ x₁ : K} {i j k l m n d N p q D c r s M : ℕ} {w : Weight} {L : ℤ}
variable {A B T : K[X]}


def pull (z : K) (n : ℕ) (R : Plane K) :=
  center (-z) (reindex (dir (-1) 1) n 1 R)

private theorem raw_bound (hs : Bound (dir (-1) 1) R n) (hx : Bound (axis 0) R i) :
    Bound (dir 1 1) (reindex (dir (-1) 1) n 1 R) (↑(i+n:ℕ)) := by
  intro d hd
  obtain ⟨u,hu,rfl⟩ := reindex_hit hd
  have ht := hx _ hu
  rw [wt_axis] at ht
  rw [wt_dir,idx_left,idx_right,Int.toNat_of_nonneg (sub_nonneg.mpr (hs _ hu)),wt_dir]
  omega

private theorem pull_bound (hs : Bound (dir (-1) 1) R n) (hx : Bound (axis 0) R i) (z : K) :
    Bound (dir 1 1) (pull z n R) (↑(i+n:ℕ)) :=
  (raw_bound hs hx).subst (bound_x K _) (bound_center (by decide) _)

private theorem raw_zoom (hs : Bound (dir (-1) 1) R n) :
    zoom 1 1 (reindex (dir (-1) 1) n 1 R) = x K^n*R := by
  rw [R.as_sum,map_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have he : ((n:ℤ)-wt (dir (-1) 1) d).toNat+d 1 = n+d 0 := by
    have hh := hs _ hd
    rw [wt_dir] at hh ⊢
    omega
  rw [reindex_term,zoom,pow_one,map_mul,subst_C,map_mul,map_pow,map_pow,subst_x,subst_y,
    mul_pow,← mul_assoc (x K ^ _),← pow_add,he,pow_add,monomial_pair]
  ring

private theorem pull_chart (hs : Bound (dir (-1) 1) R n) (z : K) :
    chart z (pull z n R) = x K^n*R := by
  have hu (W : Plane K) : center z (center (-z) W) = W := by
    simp [center,subst_subst,add_assoc]
  exact (congrArg (zoom 1 1) (hu _)).trans (raw_zoom hs)

private theorem raw_eval (h : f.Monic) (hz : z ≠ 0) :
    (border (pull z f.natDegree (vertical f))).eval 0 ≠ 0 := by
  let n := f.natDegree
  let G := reindex (dir (-1) 1) n 1 (vertical f)
  have hg : border G = X^n := by
    have hb : Bound (dir 1 1) G n := by
      simpa only [zero_add] using raw_bound (vbound f).2 (i := 0) (vbound f).1
    ext j
    rw [coeff_X_pow]
    split
    · rename_i he
      subst j
      have he := entry_zoom 1 (by decide : 0 < 1) G 0 n
      rw [show zoom 1 1 G = x K^n*vertical f from raw_zoom (vbound f).2,
        one_mul,one_mul,zero_add,entry_row,border_vertical,entry,← border_coeff] at he
      exact he.symm.trans h.coeff_natDegree
    rename_i he
    rw [border_coeff]
    by_contra hn
    have hl := hb _ (MvPolynomial.mem_support_iff.mpr hn)
    rw [wt_dir,idx_left,idx_right] at hl
    have ht := entry_zoom 1 (by decide : 0 < 1) G 0 j
    rw [show zoom 1 1 G = x K^n*vertical f from raw_zoom (vbound f).2,
      one_mul,one_mul,zero_add,entry_x_pow_mul (by omega : j < n)] at ht
    exact hn ht.symm
  change (border (center (-z) G)).eval 0 ≠ 0
  rw [border_center,hg,pow_comp,X_comp]
  simp [hz]

private theorem cancel_scalar (ha : α ≠ 0) (h : Reaches (MvPolynomial.C α*R) m) :
    Reaches R m := by
  unfold Reaches at h
  rw [face_C_mul] at h
  exact ⟨x_pow_cancel (by rw [border_C]; exact C_ne_zero.mpr ha) h.1,
    fun hd => h.2 (dvd_mul_of_dvd_right hd _)⟩

private theorem cancel_center (h : Reaches (center z R) m) (hb : Bound (dir 1 1) R m) :
    Reaches R m := by
  have ht : face (dir 1 1) m (center z R) = face (dir 1 1) m R := by
    let w := dir 1 1
    have h₁ (i : Fin 2) : face w (w i) (MvPolynomial.X i : Plane K) = MvPolynomial.X i :=
      (MvPolynomial.isWeightedHomogeneous_X K w i).weightedHomogeneousComponent_same
    rw [center,hb.face_subst (bound_x K _) (bound_center (by decide) z),map_add,
      (bound_C _ _).face_zero (by decide),add_zero,h₁,h₁,subst_id]
  unfold Reaches at h
  rwa [ht] at h

private theorem raw_degree (hs : Bound (dir (-1) 1) R n)
    (h : Reaches (reindex (dir (-1) 1) n 1 R) (6+n)) :
    30+(coeffX R 6).natDegree = 6+n := by
  let U := reindex (dir (-1) 1) n 1 R
  let H := face (dir 1 1) (↑(6+n:ℕ)) U
  obtain ⟨d,hd,hl⟩ : ∃ d ∈ H.support, d 0 < 31 := by
    by_contra! hh
    exact h.2 (x_pow_dvd hh)
  have hu : 30 ≤ d 0 := by
    by_contra! hv
    have he := x_dvd_entry h.1 hv (d 1)
    rw [entry,idx_eta] at he
    exact MvPolynomial.mem_support_iff.mp hd he
  have hw := (mem_face_iff.mp hd).2
  rw [wt_dir] at hw
  have he (i j : ℕ) (hij : i+j = 6+n) :
      entry H i j = (coeffX R 6).coeff j := by
    have ht := entry_zoom 1 (by decide : 0 < 1) U i j
    rw [show zoom 1 1 U = x K^n*R from raw_zoom hs,one_mul,one_mul,hij,entry_pad] at ht
    rw [coeffX_coeff,ht]
    unfold H
    rw [entry,coeff_face,ite_eq_left (by rw [wt_dir,idx_left,idx_right]; omega)]
    rfl
  have hx : (coeffX R 6).coeff (d 1) ≠ 0 := by
    rw [← he (d 0) _ (by omega),entry,idx_eta]
    exact MvPolynomial.mem_support_iff.mp hd
  have hy := le_natDegree_of_ne_zero hx
  have hp : (coeffX R 6).natDegree ≤ d 1 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    by_cases hv : j ≤ 6+n
    · rw [← he (6+n-j) j (by omega)]
      exact x_dvd_entry h.1 (by omega) _
    by_contra hn
    rw [coeffX_coeff,entry] at hn
    have hk := hs _ (MvPolynomial.mem_support_iff.mpr hn)
    rw [wt_dir,idx_left,idx_right] at hk
    omega
  omega

private theorem pull_order (hl : Link P Q U V z α β) (h : Lift U V R f) :
    let n := (mark f).natDegree
    x K^(67+3*n) ∣ chart z ((pull z n (vertical (mark f)))^3*Q-
      P*(MvPolynomial.C (α/β)*pull z (20+3*n) R)) := by
  intro n
  have he : β*(α/β) = α := by field_simp [hl.bn]
  apply x_pow_cancel (P := MvPolynomial.C β) (by rw [border_C]; exact C_ne_zero.mpr hl.bn)
  rw [map_sub,map_mul,map_mul,map_pow,map_mul,chart_C,pull_chart h.side,
    pull_chart (vbound (mark f)).2]
  have hx : MvPolynomial.C β*( (x K^n*vertical (mark f))^3*chart z Q-
      chart z P*(MvPolynomial.C (α/β)*(x K^(20+3*n)*R))) =
      x K^(60+3*n)*(vertical (mark f)^3*V-U*R) := by
    have ht : MvPolynomial.C β*MvPolynomial.C (α/β) = (MvPolynomial.C α : Plane K) := by
      rw [← map_mul,he]
    simp only [pow_add,show 3*n = n*3 from mul_comm _ _,pow_mul]
    linear_combination
      (x K^n)^3*vertical (mark f)^3*hl.second -
      x K^20*(x K^n)^3*R*hl.first -
      chart z P*x K^20*(x K^n)^3*R*ht
  rw [hx,show 67+3*n = 60+3*n+7 by omega,pow_add]
  exact mul_dvd_mul_left _ h.division

theorem Lift.degree [CharZero K] [IsAlgClosed K] (h : Lift U V R f) (g : Next U V f t)
    (hl : Link P Q U V z α β) (hp : Fixed P Q A z J a b) :
    (mark f).natDegree = 2 ∧ (coeffX R 6).natDegree = 2 := by
  let n := (mark f).natDegree
  have hg : Bound (dir 1 1) (pull z n (vertical (mark f))) (↑n) := by
    simpa using pull_bound (vbound (mark f)).2 (i := 0) (vbound _).1 z
  have hr := pull_bound h.side (i := 6) h.bound z
  have ht := hp.top (raw_eval (mark_monic f) hp.zn) hg
    ((hr.C_mul (α/β)).mono (by omega)) (pull_order hl h)
  have hh := cancel_scalar (div_ne_zero hl.an hl.bn) ht
  rw [show 26+3*n = 6+(20+3*n) by omega] at hh
  have he := raw_degree h.side (cancel_center hh (raw_bound h.side (i := 6) h.bound))
  have := g.number
  omega

end J2.Twenty375
