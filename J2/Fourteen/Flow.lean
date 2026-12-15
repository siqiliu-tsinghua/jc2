module

public import J2.Fourteen.Variation

/-! # Dilation at the first layer and the remaining homogeneous equation -/

@[expose] public section
noncomputable section
namespace J2.Fourteen
open Polynomial GD

variable {K : Type*} [Field K] {A B p q S T U V N W f g L : K[X]}
    {κ J u v a b c d μ : K} {i j k m n : ℕ}

/-- The infinitesimal change given by a simultaneous dilation. -/
def move (a : K) (m : ℕ) (A : K[X]) : K[X] :=
  C a*(4*GD.radial A-m*A)

theorem coeff_move (a : K) (m : ℕ) (A : K[X]) (i : ℕ) :
    (move a m A).coeff i = a*(4*i-m)*A.coeff i := by
  rw [move,coeff_C_mul,coeff_sub,← map_ofNat C (n := 4),← map_natCast C (n := m),
    coeff_C_mul,coeff_C_mul,radial_coeff]
  ring

theorem move_bound (h : p.natDegree ≤ n) (v : K) (m : ℕ) :
    (move v m p).natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeff_move,coeff_eq_zero_of_natDegree_lt (h.trans_lt hi),mul_zero]

theorem move_dvd (h : X ∣ p) (v : K) (m : ℕ) : X ∣ move v m p := by
  rw [X_dvd_iff] at h ⊢
  rw [coeff_move,h,mul_zero]

theorem Terminal.dilation (h : Terminal A B κ) (v : K) :
    Variation 8 A B (move v 4 A) (move v 5 B) := by
  have hd := congrArg derivative h.eqn
  unfold Variation move GD.radial
  norm_num only [map_sub,derivative_mul,derivative_C,derivative_X,derivative_ofNat,
    Nat.cast_ofNat] at hd ⊢
  linear_combination 4*C v*h.eqn-4*C v*X*hd

variable [CharZero K]

theorem Terminal.first (h : Terminal A B κ) (hp : X ∣ p) (hq : X ∣ q)
    (he : Variation 8 A B p q) (hl : p.natDegree ≤ 12) (hn : p.coeff 12 ≠ 0) :
    ∃ v c : K, v ≠ 0 ∧ p = move v 4 A ∧ q = move v 5 B+C c*A := by
  have ha : A.coeff 12 ≠ 0 := by
    rw [← h.da,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (by rw [h.da]; decide : 0 < A.natDegree))
  let v := p.coeff 12/(44*A.coeff 12)
  have hv := mul_ne_zero (by norm_num : (44:K) ≠ 0) ha
  have hv' : Variation 8 A B (p-move v 4 A) (q-move v 5 B) := by
    have hv' := h.dilation v
    unfold Variation at *
    rw [map_sub,map_sub]
    linear_combination he-hv'
  have hd : (p-move v 4 A).natDegree < 12 := by
    have hu := (natDegree_sub_le p (move v 4 A)).trans (max_le hl (move_bound h.da.le v 4))
    by_contra! hh
    have hw := le_antisymm hu hh
    have hb := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (by
      rw [hw]; decide : 0 < (p-move v 4 A).natDegree))
    apply hb
    rw [← coeff_natDegree,hw,coeff_sub,coeff_move]
    push_cast
    linear_combination -(div_mul_cancel₀ (p.coeff 12) hv)
  obtain ⟨ht,c,hc⟩ := h.unique (dvd_sub hp (move_dvd h.za _ _)) (dvd_sub hq (move_dvd h.zb _ _)) hv' hd
  exact ⟨v,c,div_ne_zero hn hv,sub_eq_zero.mp ht,by rw [add_comm,← hc,sub_add_cancel]⟩

omit [CharZero K] in
theorem Second.clean (h : Second A B p (q+C c*A) S T) :
    Second A B p q S (T-C c*p) := by
  unfold Second at *
  rw [map_add,derivative_C_mul] at h
  rw [map_sub,derivative_C_mul]
  linear_combination h

omit [CharZero K] in
theorem Second.remainder (h : Second A B p q S T) (he : Variation 8 A B p q)
    (hp : p = move v 4 A) (hq : q = move v 5 B) :
    Variation 7 A B (2*S-move v 3 p) (2*T-move v 4 q) := by
  unfold Second at h
  unfold Variation at he ⊢
  unfold move GD.radial at hp hq ⊢
  norm_num at he hp hq ⊢
  have hh := congrArg derivative he
  have h₁ := congrArg derivative hp
  have h₂ := congrArg derivative hq
  simp only [map_add,map_sub,derivative_mul,derivative_ofNat,derivative_zero,derivative_C,derivative_X] at hh h₁ h₂ ⊢
  linear_combination 2*h-4*C v*X*hh+3*C v*he
    -3*p*h₂+4*q*h₁-3*derivative q*hp+4*derivative p*hq

/-- The degree bound singles out the homogeneous solution of order twenty-one. -/
structure Layer (A p Z W : K[X]) (v : K) : Prop where
  active : v ≠ 0
  dp : p.natDegree ≤ 12
  dz : Z.natDegree ≤ 12
  dw : W.natDegree ≤ 21
  low : X^2 ∣ W
  first : p = move v 4 A
  second : theta 7 4 A W = 7*(X^2*Z)

theorem Terminal.layers (h : Terminal A B κ) (hp : X ∣ p) (hq : X ∣ q)
    (hs : X ∣ S) (ht : X ∣ T) (hl : p.natDegree ≤ 12) (hd : S.natDegree ≤ 12)
    (hn : p.coeff 12 ≠ 0) (he : Variation 8 A B p q) (h₂ : Second A B p q S T) :
    ∃ v W, Layer A p (2*S-move v 3 p) W v := by
  obtain ⟨v,c,hv,hp',rfl⟩ := h.first hp hq he hl hn
  have he' := h.dilation v
  rw [← hp'] at he'
  have hr := h₂.clean.remainder he' hp' rfl
  have hdiv {U V : K[X]} (hu : X ∣ U) (hw : X ∣ V) (m : ℕ) :
      X ∣ 2*U-move v m V := dvd_sub (dvd_mul_of_dvd_right hu _) (move_dvd hw v m)
  obtain ⟨W,hw,_,hθ⟩ := h.parameter (hdiv hs hp 3)
    (hdiv (dvd_sub ht (dvd_mul_of_dvd_right hp _)) (move_dvd h.zb v 5) 4) hr
  let Z := 2*S-move v 3 p
  have hz : Z.natDegree ≤ 12 := by
    apply (natDegree_sub_le ..).trans
    exact max_le (natDegree_mul_le.trans (by rw [natDegree_ofNat,zero_add]; exact hd))
      (move_bound hl _ _)
  norm_num at hθ
  refine ⟨v,W,hv,hl,hz,?_,hw,hp',hθ⟩
  by_contra! hn
  have ha := ne_zero_of_natDegree_gt (by rw [h.da]; decide : 0 < A.natDegree)
  have hu := (theta_degree ha (ne_zero_of_natDegree_gt (Nat.zero_lt_of_lt hn))
    (by rw [h.da]; omega : 7*A.natDegree ≠ 4*W.natDegree)).2
  rw [hθ,h.da] at hu
  have hh : (7*(X^2*Z)).natDegree ≤ 14 := by
    apply natDegree_mul_le.trans
    rw [natDegree_ofNat,zero_add]
    apply natDegree_mul_le.trans
    rw [natDegree_X_pow]; omega
  change (7*(X^2*Z)).natDegree = _ at hu
  omega

end J2.Fourteen
