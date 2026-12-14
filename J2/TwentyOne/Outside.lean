module

public import J2.UnitGap.Focus
public import J2.Poles.TripleHeight
public import J2.Poles.MonicChart
public import J2.Residue.TiltedMoment

/-! # The upper slopes of the twenty-onefold column -/

@[expose] public section
noncomputable section
namespace J2.TwentyOne
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v : K} {i j k l m n d N : ℕ} {w : Weight} {L : ℤ}

structure Column (P Q : Plane K) (f : Polynomial K) (J : K) : Prop extends
    Face 2 3 18 2 27 P Q f J where
  mark : f.rootMultiplicity 0 = 21

namespace Column
variable (h : Column P Q f J)
include h

theorem degreeP : (border P).natDegree = 54 := by
  rw [h.first,natDegree_pow,h.degree]

theorem coeff : (border P).coeff 54 = 1 := by
  rw [← h.degreeP,coeff_natDegree,h.first,(h.monic.pow _).leadingCoeff]

theorem vertex : idx 0 54 ∈ P.support := by
  apply MvPolynomial.mem_support_iff.mpr
  rw [← border_coeff,h.coeff]
  exact one_ne_zero

theorem tall : Tall P 36 2 (f^2) := by
  have hn := pow_ne_zero 2 h.monic.ne_zero
  refine ⟨by decide,by decide,layer_border h.first hn _,
    not_full_of_order hn (z := 0) ?_ ?_,?_⟩
  · rw [order_pow h.monic.ne_zero,h.mark]; decide
  · rw [order_pow h.monic.ne_zero,h.mark,natDegree_pow,h.degree]; decide
  · rw [natDegree_pow,h.degree]; decide

variable [CharZero K] [IsAlgClosed K]

theorem pure (hx : 0 < w 0) (hy : w 0 < w 1) (hp : Level w P 54) :
    ∃ z : K, PureRow w P 54 z := by
  have hd : w 0*(36:ℕ) < (54:ℕ)*w 1 := by omega
  have ht := top_of_mem hp h.vertex (by simp [wt_idx])
  have hf := ht.faceCol_ne hx.ne'
  have hdeg := hp.faceCol_degree h.vertex hx (hx.trans hy)
  by_contra hh
  obtain ⟨hu,z,hz,hdiv⟩ := outer_pole (E := 36) (F := 54) (c := 2) h.equation h.jn
    (by decide) h.vertex (by decide) (by decide) hx (hx.trans hy) hd hp hh
  let g := faceCol w ((54:ℕ)*w 1) P
  have h₁ (z : K) : 18 ∣ g.rootMultiplicity z := by
    have hg := h.tall.outer (layer_border h.second (pow_ne_zero 3 h.monic.ne_zero) 54)
      h.jn (by decide) h.equation
    have := hg.2 (hx.trans hy) hx.ne' hd ht z
    unfold g
    omega
  have hlt : g.rootMultiplicity z < 54 := lt_of_le_of_ne
    ((order_le_degree g z).trans_eq hdeg) (fun hz => hh ⟨z,full_multiplicity hf hdeg hz⟩)
  change 0 < g.rootMultiplicity z at hz
  change g.natDegree = 54 at hdeg
  change _ ∣ _ * (g.rootMultiplicity z : ℤ) at hdiv
  have h₂ := h₁ z
  have hu' : 0 < w 0*(2:ℕ)-w 1 := by omega
  have h₃ := Int.le_of_dvd (mul_pos hu' (Nat.cast_pos.mpr hz)) hdiv
  have h₅ : 18 < g.rootMultiplicity z := by
    by_contra! hn
    have := mul_le_mul_of_nonneg_left (show (g.rootMultiplicity z : ℤ) ≤ 18 by omega) hu'.le
    omega
  have hg : Gaps 2 g := nonintegral_gap (by
    rintro ⟨k,hk⟩
    have h₆ : 1 < k := lt_of_mul_lt_mul_left (by rw [mul_one,← hk]; exact hy) hx.le
    have := mul_le_mul_of_nonneg_left (show 2 ≤ k by omega) hx.le
    omega)
  by_cases he : z = 0
  · rw [he] at hlt h₅ h₂
    obtain ⟨y,_,hy',h₇⟩ := hg.order_at_zero hf (hlt.trans_eq hdeg.symm)
    have := Nat.le_of_dvd hy' (h₁ y)
    omega
  have := hg.order_bound he
  omega

theorem guide (hp : Level (dir 1 1) P 54) : Level (dir 1 1) Q 81 := by
  have hg := h.tall.outer (layer_border h.second (pow_ne_zero 3 h.monic.ne_zero) 54)
    h.jn (by decide) h.equation
  obtain ⟨b,hb⟩ := top_exists (dir 1 1)
    (show Q ≠ 0 from fun hz => (pow_ne_zero 3 h.monic.ne_zero)
      (by rw [← h.second,hz,map_zero]))
  have ht := top_of_mem hp h.vertex (by simp [wt_idx])
  have he := hg.1 (by decide) (by decide) ht hb
  rw [dir_zero,dir_one] at he
  apply hb.bound.mono
  rw [dir_one]
  omega

theorem lower (ht : Level (dir 1 4) P 54) :
    ∃ U V, Column U V f J ∧ Level (dir 1 1) U 54 :=
  UnitGap.lower (A := fun U V => Column U V f J) (by decide) h
    (fun u hi hh => ⟨hh.toFace.shear u (by omega),hh.mark⟩)
    (fun hh hx hy hp => hh.pure hx hy hp) (l := 4) (by decide) ht

end Column

end J2.TwentyOne
