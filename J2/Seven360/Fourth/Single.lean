module

public import J2.Seven360.Fourth.Link

/-! # The single sevenfold pole would give a minor of order 53 -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

namespace Fourth

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W Z : Plane K} {z a J r ε : K} {f M A B D E : K[X]}
    {b i j k l m n d : ℕ} {s : Finset K}

variable {w : K} {L' : ℕ → K[X]}

variable {α β u v c e : K}

open Minors Hankel RationalMinors

theorem inner (h : Sites 20 U V f J {z} M)
    (t : AtIndex U (vertical ((X-C z)^j)*V) 40 100 i a) (hj : j ≤ 2) :
    (2*i < 8+j → a = 0) ∧ (2*i = 8+j → a ≠ 0) := by
  obtain ⟨Z,c⟩ := h.clear
  obtain ⟨B,R,p,rfl⟩ := t
  have ht : Read U (vertical ((X-C z)^j)*V) B 40 100 (slice R 39) := ⟨_,p,rfl⟩
  have hz : z ∈ ({z} : Finset K) := by simp
  have hr := c.edge h (k := 6) (by simp) (n := 100) (by decide) hz ht
    (l := j) (by omega) (by simp [nodes])
  have hx : (expand K 2 (slice R 39)).coeff (2*i) = entry R i 39 := by
    rw [Nat.mul_comm,coeff_expand_mul (by decide : 0 < 2),slice_coeff]
  change (2*i < 8+j → entry R i 39 = 0) ∧ (2*i = 8+j → entry R i 39 ≠ 0)
  refine ⟨fun hlt => hx.symm.trans (hr.smaller hlt).coeff,fun he => ?_⟩
  rw [← hx,he,hr.coeff]
  have ha := c.angular h hz (a := 1) one_ne_zero
  rw [nodes_derivative hz,show nodes (({z} : Finset K).erase z) = 1 by simp [nodes],eval_one]
  rcases show j = 0 ∨ j = 2 by omega with rfl|rfl
  · exact ha.1
  exact ha.2.1

theorem inner_at (h : Sites 20 U V f J {z} M)
    (p : Side.Passage P Q U V 20 1 29 α β)
    (t : Read P ((y K-MvPolynomial.C z*x K)^j*Q) T 48 400 A)
    (hj : j ≤ 2) (hk : k ≤ 5) (hkj : 2*(k-1) < 8+j)
    (he : i = 21+j+1*k) :
    X^i ∣ A ∧ (2*k = 8+j → A.coeff i ≠ 0) := by
  have hd : (border U).natDegree = 40 := by rw [h.first,natDegree_pow,h.degree]
  have hm : (border U).Monic := by rw [h.first]; exact h.monic.pow _
  obtain ⟨R,hR,rfl⟩ := t
  have ha (i : ℕ) : AtIndex P ((y K-MvPolynomial.C z*x K)^j*Q) 48 400 i
      ((slice R (48-1)).coeff i) := ⟨T,R,hR,(slice_coeff ..).symm⟩
  constructor
  · refine X_pow_dvd_iff.mpr fun l hl => ?_
    by_contra hn
    obtain ⟨hh,hu⟩ := p.drop (ha l) (by omega) (by omega) (.inl hn)
    apply mul_ne_zero (div_ne_zero p.unit' p.unit) hn
    apply hu.below (by decide) (by decide) (k := k) (by omega) (by omega) hm hd
    intro B S hS n hn'
    exact (inner h ⟨B,S,hS,rfl⟩ hj).1 (by omega)
  intro hk'
  have hu := (p.drop (ha i) (by omega) (by omega) (.inr (by omega))).2
  rw [show i-(20+1+j) = 1*k by omega] at hu
  obtain ⟨B,S,hS,_,hv⟩ := hu.unramify (by decide) (by decide) (by omega) hm hd
  exact right_ne_zero_of_mul ((inner h ⟨B,S,hS,hv⟩ hj).2 hk')

omit [CharZero K] [IsAlgClosed K] in
theorem difference (hA : X^25 ∣ A) (ha : A.coeff 25 ≠ 0)
    (hB : X^27 ∣ B) (hD : X^28 ∣ D) (hd : D.coeff 28 ≠ 0) :
    X^53 ∣ A*D-B*B ∧ (A*D-B*B).coeff 53 ≠ 0 := by
  have h₁ : X^53 ∣ A*D := by rw [show 53 = 25+28 from rfl,pow_add]; exact mul_dvd_mul hA hD
  have h₂ : X^54 ∣ B*B := by rw [show 54 = 27+27 from rfl,pow_add]; exact mul_dvd_mul hB hB
  refine ⟨dvd_sub h₁ ((pow_dvd_pow _ (by decide : 53 ≤ 54)).trans h₂),?_⟩
  rw [coeff_sub,X_pow_dvd_iff.mp h₂ 53 (by decide),sub_zero]
  obtain ⟨F,rfl⟩ := hA
  obtain ⟨G,rfl⟩ := hD
  rw [mul_mul_mul_comm,← pow_add]
  norm_num only [coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,coeff_zero_eq_eval_zero,
    eval_mul] at ha hd ⊢
  exact mul_ne_zero ha hd

theorem second (h : Sites 20 U V f J {z} M) (p : Side.Passage P Q U V 20 1 29 α β)
    (t : Minors.Table P Q T 48 400 1 L') :
    X^53 ∣ (principal L' 2).det ∧ (principal L' 2).det.coeff 53 ≠ 0 := by
  let u := C z*X
  let Y := y K-MvPolynomial.C z*x K
  have h₀ : Read P Q T 48 400 (L' 0) := by simpa using t 0 (by decide)
  have h₁ : Read P (y K*Q) T 48 400 (L' 1) := by simpa using t 1 (by decide)
  have h₂ := t 2 (by decide)
  have hB : Read P (Y^1*Q) T 48 400 (L' 1+-u*L' 0) := by
    convert h₁.add (mult h₀ (-u)) using 2
    simp only [Y,u,map_neg,map_mul,along_C,along_X]; ring
  have hD : Read P (Y^2*Q) T 48 400 (L' 2+-u*(L' 1+(L' 1+-u*L' 0))) := by
    convert h₂.add (mult (h₁.add hB) (-u)) using 2
    simp only [Y,u,map_neg,map_mul,along_C,along_X]; ring
  have hA := inner_at h p (A := L' 0) (T := T) (j := 0) (by simpa using h₀) (by decide)
    (k := 4) (by decide) (by decide) (i := 25) rfl
  have hb := inner_at h p hB (by decide) (k := 5) (by decide) (by decide) (i := 27) rfl
  have hd := inner_at h p hD (by decide) (k := 5) (by decide) (by decide) (i := 28) rfl
  rw [two,show L' 0*L' 2-L' 1*L' 1 =
    L' 0*(L' 2+-u*(L' 1+(L' 1+-u*L' 0)))-(L' 1+-u*L' 0)*(L' 1+-u*L' 0) by ring]
  exact difference hA.1 (hA.2 rfl) hb.1 hd.1 (hd.2 rfl)

end Fourth

end J2.Seven360
