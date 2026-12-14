module

public import J2.FourAngle.Division

/-! # A quadratic square cannot have the required cubic contact -/

@[expose] public section
noncomputable section
namespace J2.FourAngle
open Polynomial

variable {K : Type*} [Field K] [CharZero K]
    {A B U V W H T R S D F G P Q : Polynomial K} {a b c u L : K}

variable [IsAlgClosed K]

theorem no_square (hr : R.natDegree = 1) (hp : P.natDegree ≤ 2)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (he : P^2+C a = R^3*(Q*R+C b)) : False := by
  have hR : R ≠ 0 := by intro h; simp [h] at hr
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root R (by rw [degree_eq_natDegree hR,hr]; decide)
  rw [IsRoot.def] at hz
  have hv := congrArg (eval z) he
  simp [hz] at hv
  have hn : P.eval z ≠ 0 := by intro h; simp [h,ha] at hv
  have hc : C (P.eval z)^2+C a = 0 := by rw [← map_pow,← map_add,hv,map_zero]
  have h₁ : (P+C (P.eval z))*(P-C (P.eval z)) = R^3*(Q*R+C b) := by
    linear_combination he-hc
  have h₂ : (P+C (P.eval z))*(P-C (P.eval z)) ≠ 0 := by
    rw [h₁]
    apply mul_ne_zero (pow_ne_zero _ hR)
    intro h
    exact hb (by simpa [hz] using congrArg (eval z) h)
  have h₃ := (le_rootMultiplicity_iff h₂ (a := z) (n := 3)).mpr
    ((pow_dvd_pow_of_dvd (dvd_iff_isRoot.mpr hz) _).trans
      (by rw [h₁]; exact dvd_mul_right _ _))
  have h₄ : ¬ (P+C (P.eval z)).IsRoot z := by
    rw [IsRoot.def,eval_add,eval_C,← two_mul]
    exact mul_ne_zero (by norm_num) hn
  rw [rootMultiplicity_mul h₂,rootMultiplicity_eq_zero h₄,zero_add] at h₃
  have hd := order_le_degree (P-C (P.eval z)) z
  have : (P-C (P.eval z)).natDegree ≤ 2 := by compute_degree; omega
  omega

theorem final_square (hr : R.natDegree = 1) (ht : T.natDegree ≤ 2)
    (hl : L ≠ 0) (he : 18*R^2*W-T^2 = C L) (hv : C L*W = 6*R-C a*T) : False := by
  let P := C L*T+9*C a*R^2
  have hp : P.natDegree ≤ 2 := by unfold P; compute_degree; omega
  apply no_square hr hp (pow_ne_zero 3 hl)
    (mul_ne_zero (by norm_num : (108:K) ≠ 0) hl) (Q := 81*C a^2)
  unfold P
  rw [map_mul,map_pow,map_ofNat]
  linear_combination -C L^2*he + 18*C L*R^2*hv

omit [IsAlgClosed K] in
theorem Rows.nonzero (h : Rows A B U H V T R S) : R ≠ 0 := by
  intro hz
  have he : S = V*T := by rw [h.fifth,hz,mul_zero,sub_zero]
  have ht : T ≠ 0 := by intro ht; have := h.ds; simp [he,ht] at this
  have hv : V ≠ 0 := by intro hv; have := h.ds; simp [he,hv] at this
  have hu : U ≠ 0 := by intro hu; have := h.du; simp [hu] at this
  have hd := h.ds
  rw [he,natDegree_mul hv ht] at hd
  have hh : (U*T).natDegree = (3*V^2).natDegree := by
    rw [sub_eq_zero.mp (h.fourth.symm.trans hz)]
  rw [natDegree_mul hu ht,natDegree_mul (by norm_num) (pow_ne_zero _ hv),natDegree_ofNat,
    natDegree_pow,h.du] at hh
  omega

omit [IsAlgClosed K] in
theorem Rows.linear (h : Rows A B U H V T R S) (hw : W.natDegree = 2)
    (he : V = R*W) : R.natDegree = 1 := by
  have hr := h.dr
  by_contra hn
  have hr' : R.natDegree = 0 := by omega
  have hv : V.natDegree ≤ 2 := by rw [he]; exact natDegree_mul_le.trans (by omega)
  have ht : T.natDegree ≤ 0 := by
    have hl : (U*T).natDegree ≤ 4 := by
      rw [show U*T = 3*V^2-R by rw [h.fourth]; ring]
      compute_degree; omega
    exact strip h.du (by decide) hl
  have hs := h.ds
  have hh : (6*U*R).natDegree ≤ 2 := by
    rw [show 6*U*R = V*T-S by rw [h.fifth]; ring]
    compute_degree; omega
  have hu : U ≠ 0 := by intro hu; have := h.du; simp [hu] at this
  rw [natDegree_mul (mul_ne_zero (by norm_num) hu) h.nonzero,
    natDegree_mul (by norm_num) hu,natDegree_ofNat,h.du] at hh
  omega

theorem Rows.no_quadratic (h : Rows A B U H V T R S) (hw : W.natDegree = 2)
    (he : V = R*W) : False := by
  have hr := h.linear hw he
  have hv : S = R*(W*T-6*U) := by rw [h.fifth,he]; ring
  have hh : (W*T-6*U).natDegree = 0 :=
    deg_of_product hr (by decide : 0 < 1) (hv.symm ▸ h.ds)
  obtain ⟨a,ha⟩ := natDegree_eq_zero.mp hh
  have hq : (18*R^2*W-T^2)*W = 6*R-C a*T := by
    rw [ha]
    have hg := h.fourth
    rw [he] at hg
    linear_combination -6*hg
  have ht := h.dt
  have hl : (18*R^2*W-T^2).natDegree ≤ 0 := by
    have hl : (W*(18*R^2*W-T^2)).natDegree ≤ 2 := by
      rw [mul_comm,hq]
      compute_degree; omega
    exact strip hw (by decide) hl
  obtain ⟨L,hL⟩ := natDegree_eq_zero.mp (Nat.eq_zero_of_le_zero hl)
  rw [← hL] at hq
  apply final_square hr ht _ hL.symm hq
  intro hz
  have hs := h.ds
  have hS : S ≠ 0 := by intro h; simp [h] at hs
  have hc : C a ≠ 0 := by intro hh; rw [hv,← ha,hh,mul_zero] at hS; contradiction
  rw [hz,map_zero,zero_mul] at hq
  have hd : T.natDegree = 1 := by
    have hd := congrArg natDegree (sub_eq_zero.mp hq.symm)
    rw [natDegree_mul (by norm_num) h.nonzero,natDegree_ofNat,hr,
      natDegree_C_mul (by simpa using hc)] at hd
    exact hd.symm
  have hf : (6*U).natDegree ≤ 3 := by
    rw [show 6*U = W*T-C a by rw [ha]; ring]
    compute_degree; omega
  rw [natDegree_mul (by norm_num) (by intro h₀; have := h.du; simp [h₀] at this),
    natDegree_ofNat,h.du] at hf
  omega

end J2.FourAngle
