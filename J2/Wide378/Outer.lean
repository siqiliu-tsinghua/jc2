module

public import J2.TwentyOne.End
public import J2.Poles.DoubleBox
public import J2.OneFifty.Endgame

/-! # Reducing a column of height thirty-six to its diagonal -/

@[expose] public section
noncomputable section
namespace J2.Wide378
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v : K} {i j k l m n d N : ℕ} {w : Weight} {L : ℤ}

structure Column (k : ℕ) (P Q : Plane K) (f : Polynomial K) (J : K) : Prop extends
    Face 2 3 18 2 36 P Q f J where
  mark : f.rootMultiplicity 0 = k
  kp : 18 < k
  ku : k < 36
  light : ∀ t : K, t ≠ 0 → f.rootMultiplicity t ≤ 9

namespace Column
variable (h : Column k P Q f J)
include h

theorem degreeP : (border P).natDegree = 72 := by
  rw [h.first,natDegree_pow,h.degree]

theorem coeff : (border P).coeff 72 = 1 := by
  rw [← h.degreeP,coeff_natDegree,h.first,(h.monic.pow _).leadingCoeff]

theorem vertex : idx 0 72 ∈ P.support := by
  apply MvPolynomial.mem_support_iff.mpr
  rw [← border_coeff,h.coeff]
  exact one_ne_zero

theorem tall : Tall P 36 2 (f^2) := by
  have := h.kp
  have := h.ku
  have hn := pow_ne_zero 2 h.monic.ne_zero
  refine ⟨by decide,by decide,layer_border h.first hn _,
    not_full_of_order hn (z := 0) ?_ ?_,?_⟩
  · rw [order_pow h.monic.ne_zero,h.mark]; omega
  · rw [order_pow h.monic.ne_zero,h.mark,natDegree_pow,h.degree]; omega
  · rw [natDegree_pow,h.degree]; decide

variable [CharZero K] [IsAlgClosed K]

theorem pure (hx : 0 < w 0) (hy : w 0 < w 1) (hp : Level w P 72) :
    ∃ z : K, PureRow w P 72 z := by
  have hd : w 0*(36:ℕ) < (72:ℕ)*w 1 := by omega
  have ht := top_of_mem hp h.vertex (by simp [wt_idx])
  have hf := ht.faceCol_ne hx.ne'
  have hdeg := hp.faceCol_degree h.vertex hx (hx.trans hy)
  by_contra hh
  obtain ⟨hu,z,hz,hdiv⟩ := outer_pole (E := 36) (F := 54) (c := 2) h.equation h.jn
    (by decide) h.vertex (by decide) (by decide) hx (hx.trans hy) hd hp hh
  let g := faceCol w ((72:ℕ)*w 1) P
  have h₁ (z : K) : 18 ∣ g.rootMultiplicity z := by
    have hg := h.tall.outer (layer_border h.second (pow_ne_zero 3 h.monic.ne_zero) 54)
      h.jn (by decide) h.equation
    have := hg.2 (hx.trans hy) hx.ne' hd ht z
    unfold g
    omega
  have hlt : g.rootMultiplicity z < 72 := lt_of_le_of_ne
    ((order_le_degree g z).trans_eq hdeg) (fun hz => hh ⟨z,full_multiplicity hf hdeg hz⟩)
  change 0 < g.rootMultiplicity z at hz
  change g.natDegree = 72 at hdeg
  change _ ∣ _ * (g.rootMultiplicity z : ℤ) at hdiv
  have h₂ := h₁ z
  have hu' : 0 < w 0*(2:ℕ)-w 1 := by omega
  have h₃ := Int.le_of_dvd (mul_pos hu' (Nat.cast_pos.mpr hz)) hdiv
  have h₅ : 36 < g.rootMultiplicity z := by
    by_contra! hn
    have := mul_le_mul_of_nonneg_left (show (g.rootMultiplicity z : ℤ) ≤ 36 by omega) hu'.le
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

theorem guide (hp : Level (dir 1 1) P 72) : Level (dir 1 1) Q 108 := by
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

theorem lower (ht : Level (dir 1 4) P 72) :
    ∃ U V, Column k U V f J ∧ Level (dir 1 1) U 72 :=
  UnitGap.lower (A := fun U V => Column k U V f J) (by decide) h
    (fun u hi hh => ⟨hh.toFace.shear u (by omega),hh.mark,hh.kp,hh.ku,hh.light⟩)
    (fun hh hx hy hp => hh.pure hx hy hp) (l := 4) (by decide) ht

end Column

variable [CharZero K] [IsAlgClosed K]

theorem input (g : Branch P Q H z 126 2 3 90 36 3 1 18 2 k)
    (hk : 18 < k) (hu : k < 36)
    (hs : ((Sieve.Edge.mk 90 36 3 1 18 2 k).corners 2 3).all (fun t =>
      decide (t.2.sum < k+k) && t.2.all fun i => decide (i ≤ 9 ∨ i = k)) = true) :
    ∃ (U V : Plane K) (f : K[X]) (J : K), Column k U V f J ∧ Level (dir 1 1) U 72 := by
  obtain ⟨U,V,R,J,h,_,_⟩ := Cover.full g (γ := 4) rfl rfl
  obtain ⟨hz,hl⟩ := g.single_orbit (l := 9) (by decide) hs
  have ht := h.translate (z^3)
  have hh : Column k (center (z^3) U) (center (z^3) V)
      ((GD.unitLeading (col H)).comp (X+C (z^3))) J := by
    refine ⟨ht.toFace,?_,hk,hu,?_⟩
    · rw [order_comp h.monic.ne_zero (by rw [map_add,derivative_C]; simp),
        eval_add,eval_X,eval_C,zero_add,hz]
    intro t hn
    rw [order_comp h.monic.ne_zero (by rw [map_add,derivative_C]; simp),eval_add,eval_X,eval_C]
    exact hl _ (by simpa)
  obtain ⟨A,B,hc,ha⟩ := hh.lower ht.table.first
  exact ⟨A,B,_,_,hc,ha⟩

end J2.Wide378
