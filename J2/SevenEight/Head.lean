module

public import J2.SevenEight.Scale
public import J2.GD.Reflection
public import J2.Good.Specialize
public import J2.Good.Substitution

/-! # The angular equation and a good reduction of its leading pair -/

@[expose] public section
noncomputable section
namespace J2.SevenEight
open Polynomial

variable {K : Type*} [Field K] {P Q H U V : Plane K}
    {a t b c z J : K} {e k n m i j : ℕ} {R f : Polynomial K}
    {u v w d r s : K}

def head (e : ℕ) (P : Plane K) := reflect e (border P)

theorem head_entry (h : i ≤ e) (P : Plane K) :
    (head e P).coeff i = entry P 0 (e-i) := by
  rw [head,coeff_reflect,revAt_le h,border_coeff,entry]

theorem Wing.side (h : Wing e P) : (border P).natDegree ≤ e := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [border_coeff]
  exact entry_zero h.degree (by omega)

theorem Wing.head_bound (h : Wing e P) :
    (head e P).natDegree ≤ e-2 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rcases le_or_gt i e with he|he
  · rw [head_entry he]
    exact h.low _ _ (by omega)
  rw [head,coeff_reflect,revAt_eq_self_of_lt he]
  exact coeff_eq_zero_of_natDegree_lt (h.side.trans_lt he)

theorem Frame.theta (h : Frame P Q a u v w b c t) :
    GD.theta 8 7 (head 7 P) (head 8 Q) = C a*X^11 := by
  have hj := congrArg border h.eqn
  rw [border_localJac] at hj
  simp [source,moveY,bend] at hj
  have ht : GD.theta 8 7 (border P) (border Q) = -(C a*X^4) := by
    rw [GD.theta_eq]
    push_cast
    linear_combination -X * hj
  have hh := GD.reflect_theta h.left.side h.right.side (m := 8) (n := 7) (by decide)
  rw [ht,reflect_neg,reflect_C_mul_X_pow,neg_inj] at hh
  exact hh.symm

theorem Frame.full (h : Frame P Q a u v w b c t) (ha : a ≠ 0) :
    (head 7 P).natDegree = 5 ∧ (head 8 Q).natDegree = 6 := by
  have hf := h.left.head_bound
  have hg := h.right.head_bound
  have ht := GD.theta_le 8 7 (head 7 P) (head 8 Q)
  rw [h.theta,natDegree_C_mul ha,natDegree_X_pow] at ht
  omega

theorem Frame.product (h : Frame P Q a u v w b c t) (ha : a ≠ 0) :
    a = -2 * entry P 0 2 * entry Q 0 2 := by
  obtain ⟨hf,hg⟩ := h.full ha
  have ht := GD.theta_top 8 7 (head 7 P) (head 8 Q)
  rw [h.theta,← coeff_natDegree,← coeff_natDegree,hf,hg,coeff_C_mul_X_pow,
    head_entry (by decide),head_entry (by decide)] at ht
  norm_num at ht
  linear_combination ht

open Good IsLocalRing

variable {A : ValuationSubring K} {F : Polynomial A}

/-- Scale the leading face while keeping its highest nonconstant coefficient a unit. -/
structure Integral (A : ValuationSubring K) (P Q : Plane K) (a : K) : Prop where
  p : ∀ j ≤ 7, entry P 0 j ∈ A
  q : ∀ j ≤ 8, entry Q 0 j ∈ A
  source : a ∈ A
  live : ∃ y, Red A (entry P 0 2) y ∧ y ≠ 0

theorem red_head (hs : s ≠ 0) (he : F.map A.subtype = Good.dilate s (head e P))
    (i : ℕ) (hi : i ≤ e) :
    Red A (entry (J2.dilate 1 s⁻¹ (s^e) P) 0 (e-i)) ((F.map (residue A)).coeff i) := by
  refine ⟨F.coeff i,?_,(coeff_map ..).symm⟩
  rw [entry_dilate,← show (F.map A.subtype).coeff i = ↑(F.coeff i) by rw [coeff_map]; rfl,
    he,Good.coeff_dilate,head_entry hi,pow_zero,one_mul,inv_pow,pow_sub₀ s hs hi]
  field_simp

theorem integral_head (hs : s ≠ 0) (he : F.map A.subtype = Good.dilate s (head e P)) :
    ∀ j ≤ e, entry (J2.dilate 1 s⁻¹ (s^e) P) 0 j ∈ A := by
  intro j hj
  have ht := (red_head hs he (e-j) (by omega)).mem
  rwa [Nat.sub_sub_self hj] at ht

theorem Frame.over [CharZero K] [IsAlgClosed K] [CharP (ResidueField A) 47]
    (h : Frame P Q a u v w b c t) (ha : a ≠ 0) (ht : t ≠ 0) :
    ∃ U V : Plane K, ∃ a u v w b c t : K, Frame U V a u v w b c t ∧ Integral A U V a ∧ t ≠ 0 := by
  let φ := (algebraMap (ResidueField A) (AlgebraicClosure (ResidueField A))).comp (residue A)
  have hf : (head 7 P).coeff 0 = 1 := by rw [head_entry (by decide)]; exact h.left.top
  have hg : (head 8 Q).coeff 0 = 1 := by rw [head_entry (by decide)]; exact h.right.top
  obtain ⟨df,dg⟩ := h.full ha
  have jet : GD.Jet 8 7 11 (head 7 P) (head 8 Q) :=
    (GD.jet_iff (by decide) (by rw [← coeff_zero_eq_eval_zero,hf])
      (by rw [← coeff_zero_eq_eval_zero,hg])).mpr (by rw [h.theta]; exact dvd_mul_left _ _)
  obtain ⟨s,F,G,_,hs,hF,hG,_,dF,_⟩ := Good.specialize (p := 47) φ
    (by decide) (by decide) hf hg ha h.theta (by rw [df,dg]) (by decide)
    (by rw [df,dg]; decide) jet (by rw [dg]; decide) (by decide) (by decide)
  rw [df] at dF
  unfold φ at dF
  rw [← map_map,natDegree_map] at dF
  have hn : (F.map (residue A)).coeff 5 ≠ 0 := by
    rw [← dF,coeff_natDegree]
    apply leadingCoeff_ne_zero.mpr
    intro hz
    simp [hz] at dF
  have hp := integral_head hs hF
  have hq := integral_head hs hG
  have hh := h.change hs
  refine ⟨_,_,_,_,_,_,_,_,_,hh,⟨hp,hq,?_,_,red_head hs hF 5 (by decide),hn⟩,
    mul_ne_zero ht (pow_ne_zero _ hs)⟩
  rw [hh.product (mul_ne_zero (pow_ne_zero _ hs) ha)]
  exact mul_mem (mul_mem (neg_mem (by norm_num : (2:K) ∈ A)) (hp 2 (by decide))) (hq 2 (by decide))

end J2.SevenEight
