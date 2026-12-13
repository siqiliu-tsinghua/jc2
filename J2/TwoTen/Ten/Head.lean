module

public import J2.TwoTen.Ten.Coordinates
public import J2.GD.Reflection
public import J2.Good.Specialize
public import J2.Good.Substitution

/-! # The degree five and eight polynomials of the pure corner -/

@[expose] public section
noncomputable section
namespace J2.TwoTen.Ten
open Polynomial

variable {K : Type*} [Field K] {P Q : Plane K} {s : ℕ} {e δ a m c J : K}

def head (s : ℕ) (P : Plane K) := reflect (2*s) (border P)

theorem head_entry {i : ℕ} (h : i ≤ 2*s) (P : Plane K) :
    (head s P).coeff i = entry P 0 (2*s-i) := by
  rw [head,coeff_reflect,revAt_le h,border_coeff,entry]

theorem Form.side (h : Form s e δ a m P) : (border P).natDegree ≤ 2*s := by
  rw [← coeffX_zero]
  exact h.height.horizontal_degree _

theorem Form.zero (h : Form s e δ a m P) {j : ℕ} (hj : 3*j < s) :
    entry P 0 j = 0 := by
  have hb : border (trim a m P) = border P := by simp [trim,border_subst]
  rw [entry,← border_coeff,← hb,border_coeff]
  by_contra hn
  have ht := h.low _ (MvPolynomial.mem_support_iff.mpr hn)
  rw [wt_inward,idx_left,idx_right] at ht
  omega

theorem Form.head_bound (h : Form s e δ a m P) {k : ℕ} (h₁ : k ≤ 2*s)
    (h₂ : 3*(2*s-k-1) < s) : (head s P).natDegree ≤ k := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rcases le_or_gt i (2*s) with he|he
  · rw [head_entry he]
    exact h.zero (by omega)
  rw [head,coeff_reflect,revAt_eq_self_of_lt he]
  exact coeff_eq_zero_of_natDegree_lt (h.side.trans_lt he)

theorem Pair.theta (h : Pair P Q J e δ c a m) :
    GD.theta 5 3 (head 3 P) (head 5 Q) = C J*X^13 := by
  have hj := congrArg border h.eqn
  rw [border_localJac] at hj
  simp [target,path] at hj
  have ht : GD.theta 5 3 (border P) (border Q) = -(C J*X^3) := by
    rw [GD.theta_eq]
    push_cast
    linear_combination -X * hj
  have hh := GD.reflect_theta h.left.side h.right.side (m := 5) (n := 3) (by decide)
  rw [ht,reflect_neg,reflect_C_mul_X_pow,neg_inj] at hh
  exact hh.symm

structure Pure (f g : Polynomial K) (J : K) : Prop where
  f0 : f.coeff 0 = 1
  g0 : g.coeff 0 = 1
  df : f.natDegree = 5
  dg : g.natDegree = 8
  eqn : GD.theta 5 3 f g = C J*X^13

theorem Monic.pure (h : Monic P Q J e δ c a m) (hj : J ≠ 0) :
    Pure (head 3 P) (head 5 Q) J := by
  have hf := h.left.head_bound (k := 5) (by decide) (by decide)
  have hg := h.right.head_bound (k := 8) (by decide) (by decide)
  have ht := GD.theta_le 5 3 (head 3 P) (head 5 Q)
  rw [h.theta,natDegree_C_mul hj,natDegree_X_pow] at ht
  refine ⟨?_,?_,by omega,by omega,h.theta⟩
  · rw [head_entry (by decide)]; exact h.p
  · rw [head_entry (by decide)]; exact h.q

theorem Pure.product {f g : Polynomial K} (h : Pure f g J) :
    J = f.coeff 5 * g.coeff 8 := by
  have ht := GD.theta_top 5 3 f g
  rw [h.eqn,← coeff_natDegree,← coeff_natDegree,h.df,h.dg,coeff_C_mul_X_pow] at ht
  norm_num at ht
  linear_combination ht

theorem head_change {u : K} (hu : u ≠ 0) (s : ℕ) (P : Plane K) :
    ∀ i ≤ 2*s, entry (dilate 1 u⁻¹ (u^(2*s)) P) 0 (2*s-i) =
      (Good.dilate u (head s P)).coeff i := by
  intro i hi
  rw [entry_dilate,Good.coeff_dilate,head_entry hi,pow_zero,one_mul,inv_pow,
    pow_sub₀ u hu hi]
  field_simp

open IsLocalRing Good

def IntegralHead (A : ValuationSubring K) (P : Plane K) (s : ℕ) : Prop :=
  ∀ j ≤ 2*s, entry P 0 j ∈ A

variable {A : ValuationSubring K} {u : K} {F : Polynomial A}

theorem red_head (hu : u ≠ 0) (he : F.map A.subtype = Good.dilate u (head s P))
    (i : ℕ) (hi : i ≤ 2*s) :
    Red A (entry (J2.dilate 1 u⁻¹ (u^(2*s)) P) 0 (2*s-i)) ((F.map (residue A)).coeff i) := by
  refine ⟨F.coeff i,?_,(coeff_map ..).symm⟩
  rw [head_change hu _ _ i hi,← he,coeff_map]
  rfl

theorem integral_head (hu : u ≠ 0) (he : F.map A.subtype = Good.dilate u (head s P)) :
    IntegralHead A (J2.dilate 1 u⁻¹ (u^(2*s)) P) s := by
  intro j hj
  have ht := (red_head hu he (2*s-j) (by omega)).mem
  rwa [Nat.sub_sub_self hj] at ht

theorem keep_head (hu : u ≠ 0) (he : F.map A.subtype = Good.dilate u (head s P))
    {i : ℕ} (hi : i ≤ 2*s) (hd : (F.map ((algebraMap (ResidueField A)
      (AlgebraicClosure (ResidueField A))).comp (residue A))).natDegree = i) :
    ∃ y, Red A (entry (J2.dilate 1 u⁻¹ (u^(2*s)) P) 0 (2*s-i)) y ∧ (0 < i → y ≠ 0) := by
  refine ⟨_,red_head hu he i hi,fun hp => ?_⟩
  rw [← map_map,natDegree_map] at hd
  rw [← hd,coeff_natDegree]
  apply leadingCoeff_ne_zero.mpr
  intro hz
  rw [hz,natDegree_zero] at hd
  omega

structure Integral (A : ValuationSubring K) (P Q : Plane K) (J : K) : Prop where
  p : IntegralHead A P 3
  q : IntegralHead A Q 5
  j : ∃ y, Red A J y ∧ y ≠ 0

theorem Monic.over [CharZero K] [IsAlgClosed K] [CharP (ResidueField A) 37]
    (h : Monic P Q J e δ c a m) (hj : J ≠ 0) :
    ∃ (U V : Plane K) (κ d b v t : K), Monic U V κ e d b v t ∧ Integral A U V κ := by
  let φ := (algebraMap (ResidueField A) (AlgebraicClosure (ResidueField A))).comp (residue A)
  have hh := h.pure hj
  have jet : GD.Jet 5 3 13 (head 3 P) (head 5 Q) :=
    (GD.jet_iff (by decide) (by rw [← coeff_zero_eq_eval_zero,hh.f0])
      (by rw [← coeff_zero_eq_eval_zero,hh.g0])).mpr (by rw [hh.eqn]; exact dvd_mul_left _ _)
  obtain ⟨u,F,G,_,hu,hF,hG,_,df,dg,_⟩ := Good.specialize (p := 37) φ
    (by decide) (by decide) hh.f0 hh.g0 hj hh.eqn (by rw [hh.df,hh.dg]) (by decide)
    (by rw [hh.df,hh.dg]; decide) jet (by rw [hh.dg]; decide) (by decide) (by decide)
  rw [hh.df] at df
  rw [hh.dg] at dg
  obtain ⟨y,hy,hy'⟩ := keep_head hu hF (by decide : 5 ≤ 2*3) df
  obtain ⟨v,hv,hv'⟩ := keep_head hu hG (by decide : 8 ≤ 2*5) dg
  have ht := h.change hu
  refine ⟨_,_,_,_,_,_,_,ht,integral_head hu hF,integral_head hu hG,y*v,?_,
    mul_ne_zero (hy' (by decide)) (hv' (by decide))⟩
  have hr := (ht.pure (mul_ne_zero (pow_ne_zero _ hu) hj)).product
  rw [head_entry (by decide),head_entry (by decide)] at hr
  rw [hr]
  exact hy.mul hv

end J2.TwoTen.Ten
