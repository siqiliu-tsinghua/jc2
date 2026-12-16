module

public import J2.LongSeventeen.Correction
public import J2.GD.Decompose

/-! # The simple and double factors beyond the seventeenfold root -/

@[expose] public section
noncomputable section
namespace J2.LongSeventeen
open Polynomial GD Seventeen

variable {K : Type*} [Field K] {P Q R : Plane K} {J : K} {H T D B G S : K[X]}

/-- With T = D² B the clock has the form X D B G.  The reduced
equation has just three polynomial factors, with total degree m/3 - 1. -/
def op (D B G : K[X]) :=
  28*(D*B*G)-2*(GD.radial D*B*G)-4*(D*GD.radial B*G)-6*(D*B*GD.radial G)

theorem reduced_clock {d : ℕ} (h : Tail H T d) (e : Clock 2 6 H S 1)
    (ht : T = D^2*B) (hs : S = X*D*B*G) : op D B G = 1 := by
  have hu := h.clock e
  apply mul_left_cancel₀ (mul_ne_zero X_ne_zero h.monic.ne_zero)
  unfold op GD.radial at *
  rw [ht,hs,derivative_mul,derivative_pow,derivative_mul,derivative_mul,
    derivative_mul,derivative_X] at hu
  norm_num [map_ofNat] at hu
  rw [ht]
  linear_combination hu

structure Factors (D B G : K[X]) : Prop where
  dn : D ≠ 0
  bn : B ≠ 0
  dz : D.coeff 0 ≠ 0
  bz : B.coeff 0 ≠ 0
  size : 2*D.natDegree+B.natDegree = 7
  lower : 2 ≤ D.natDegree
  length : G.natDegree = D.natDegree
  first : (D^2*B).coeff 1 = 0
  short : D.natDegree = 2 → D.coeff 1 = 0
  eqn : op D B G = 1

variable [CharZero K] [IsAlgClosed K]

/-- Above the marked root the other points are simple or double.
The clock divides by their radical; its degree fixes the length of G. -/
theorem split_clock {m : ℕ} (h : Marked m P Q H J) (t : Tail H T (m-17)) :
    ∃ D B G : K[X], D ≠ 0 ∧ B ≠ 0 ∧ D.coeff 0 ≠ 0 ∧ B.coeff 0 ≠ 0 ∧
      2*D.natDegree+B.natDegree = m-17 ∧
      2*m = 6*(1+D.natDegree+B.natDegree+G.natDegree) ∧
      T = D^2*B ∧ op D B G = 1 ∧
      ∀ z : K, z ≠ 0 → H.rootMultiplicity z = 2 → D.eval z = 0 := by
  obtain ⟨S,e⟩ := h.clock
  obtain ⟨D,B,hp⟩ := parts t.monic.ne_zero (by decide : 0 < 2)
  have hd := hp.int_ne
  have hb := hp.frac_ne
  have hu := mul_ne_zero (pow_ne_zero 2 hd) hb
  have hv := mul_ne_zero (mul_ne_zero (X_ne_zero (R := K)) hd) hb
  have ho (z : K) (hz : z ≠ 0) :
      H.rootMultiplicity z = 2*D.rootMultiplicity z+B.rootMultiplicity z := by
    rw [t.order hz,hp.split,rootMultiplicity_mul hu,order_pow hd]
  have hh := t.degree
  rw [hp.split,natDegree_mul (pow_ne_zero 2 hd) hb,natDegree_pow] at hh
  have hz := t.unit
  rw [hp.split,coeff_zero_eq_eval_zero,eval_mul,eval_pow,← coeff_zero_eq_eval_zero,← coeff_zero_eq_eval_zero] at hz
  have h₀ := left_ne_zero_of_mul hz
  have h₁ : D.coeff 0 ≠ 0 := fun he => h₀ (by rw [he]; norm_num)
  have h₂ := right_ne_zero_of_mul hz
  have hw (z : K) (hz : z ≠ 0) (he : H.rootMultiplicity z = 2) : D.eval z = 0 := by
    apply (rootMultiplicity_pos hd).mp
    have := hp.small z
    have := ho z hz
    omega
  have hs : X*D*B ∣ S := by
    apply dvd_of_orders hv
    intro z
    rw [rootMultiplicity_mul hv,rootMultiplicity_mul (mul_ne_zero X_ne_zero hd)]
    by_cases hn : z = 0
    · subst z
      rw [rootMultiplicity_eq_zero (p := D) (by simpa [IsRoot,← coeff_zero_eq_eval_zero] using h₁),
        rootMultiplicity_eq_zero (p := B) (by simpa [IsRoot,← coeff_zero_eq_eval_zero] using h₂),
        add_zero,add_zero]
      have hg := (e.at_root ((rootMultiplicity_pos e.nz).mp (by rw [h.root]; decide :
        0 < H.rootMultiplicity 0))).1
      exact (order_le_degree X 0).trans (by rw [natDegree_X]; exact (rootMultiplicity_pos e.nonzero).mpr hg)
    rw [rootMultiplicity_eq_zero (p := X) (by simpa [IsRoot] using hn),zero_add]
    have := ho z hn
    have := hp.small z
    have := h.light z hn
    by_cases ha : 0 < H.rootMultiplicity z
    · have := (rootMultiplicity_pos e.nonzero).mpr
        (e.at_root ((rootMultiplicity_pos e.nz).mp ha)).1
      omega
    omega
  obtain ⟨G,hG⟩ := hs
  have hG' : G ≠ 0 := fun he => e.nonzero (by rw [hG,he,mul_zero])
  have hdg : S.natDegree = 1+D.natDegree+B.natDegree+G.natDegree := by
    rw [hG,natDegree_mul hv hG',natDegree_mul (mul_ne_zero X_ne_zero hd) hb,
      natDegree_mul X_ne_zero hd,natDegree_X]
  have hm := h.multiple
  have heq := e.degree (by rw [h.degree]; omega) (by omega)
  rw [h.degree,hdg] at heq
  exact ⟨D,B,G,hd,hb,h₁,h₂,hh,heq,hp.split,reduced_clock t e hp.split hG,hw⟩

theorem decompose (h : Marked 24 P Q H J) (t : Tail H T)
    (hc : Constraint H) (ht : T.coeff 1 = 0) :
    ∃ D B G : K[X], Factors D B G := by
  obtain ⟨D,B,G,hd,hb,h₁,h₂,hh,heq,hT,ho,hw⟩ := split_clock h t
  have hl : 2 ≤ D.natDegree := by
    by_contra! hl
    have he := hc (X*D) (natDegree_mul_le.trans (by rw [natDegree_X]; omega))
      (fun z h₁ h₂ => by rw [eval_mul,hw z h₁ h₂,mul_zero])
    exact h₁ ((coeff_X_mul D 0).symm.trans he)
  exact ⟨D,B,G,hd,hb,h₁,h₂,hh,hl,by omega,hT ▸ ht,fun he => hc D he.le hw,ho⟩

end J2.LongSeventeen
