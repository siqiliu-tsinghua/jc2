module

public import J2.ThreeFortyFour.Parity
public import J2.GD.Jet.Amplitude
public import J2.PowerTrace.Budget

/-! # The local contributions to the first eleven moments at the ninth-order root -/

@[expose] public section
noncomputable section
namespace J2.ThreeFortyFour.Nine
open Polynomial Residue Poles Minors

variable {K : Type*} [Field K] {P Q R S : Plane K} {f g k F W : K[X]}
    {u J L v : K} {i j : ℕ}

theorem at_expansion {l : ℕ → K}
    (hz : ∀ i, 2*i < 10+j → W.coeff i = 0)
    (he : ∀ i, 2*i = 10+j → W.coeff i = u*l i) :
    At (10+j) (expand K 2 W) (u*moment l j) := by
  have hd : X^(10+j) ∣ expand K 2 W := by
    apply X_pow_dvd_iff.mpr
    intro d hd
    rw [coeff_expand (by decide : 0 < 2)]
    split
    · exact hz _ (by omega)
    · rfl
  obtain ⟨G,hG⟩ := hd
  refine ⟨G,hG,?_⟩
  rw [← coeff_zero_eq_eval_zero,← coeff_X_pow_mul G (10+j),zero_add,← hG,
    coeff_expand (by decide : 0 < 2),moment]
  by_cases h : 2 ∣ j
  · rw [ite_eq_left (by omega),ite_eq_left h,he _ (by omega),
      show (10+j)/2 = 5+j/2 by omega]
  rw [ite_eq_right (by omega),ite_eq_right h,mul_zero]

variable [CharZero K] [IsAlgClosed K]

structure Input (P Q R : Plane K) (F : K[X]) (J : K) : Prop extends
    Data 3 4 5 4 15 6 P Q R F J where
  root : F.rootMultiplicity 0 = 9
  light : ∀ t, t ≠ 0 → F.rootMultiplicity t ≤ 1

structure Marked (P Q : Plane K) (F : K[X]) (J : K) : Prop extends
    Face 3 4 5 4 15 P Q F J where
  root : F.rootMultiplicity 0 = 9
  light : ∀ t, t ≠ 0 → F.rootMultiplicity t ≤ 1

omit [CharZero K] [IsAlgClosed K] in
theorem Input.marked (h : Input P Q R F J) : Marked P Q F J :=
  ⟨h.toData.toFace,h.root,h.light⟩

theorem Marked.pick {B : Plane K} (h : Marked P Q F J) (hr : Piece P (y K^j*Q) B S 45 128)
    (hb : border B = border P)
    (hi : i < 10) : Value P (y K^j*Q) 27 128 i (entry S i 44) := by
  have hz : (border B).rootMultiplicity 0 = 27 := by
    rw [hb,h.first,order_pow h.monic.ne_zero,h.root]
  have hh := hr.select_power hz (by decide) (by decide) (i := i)
    (by omega : i+2*(3*5) < 128) (h.toFace.source.multiple _) (by
      intro t ht _
      rw [hb,h.first,order_pow h.monic.ne_zero]
      have := h.light t ht
      have hu : (↑(3*5:ℕ)+i-↑(4*5:ℕ):ℤ) ≤ 4 := by omega
      exact ⟨by omega,lt_of_le_of_lt (mul_le_mul_of_nonneg_right hu (Int.natCast_nonneg _))
        (by omega)⟩)
  simpa only [center,map_zero,add_zero,subst_id,AlgHom.id_apply] using hh

abbrev End (P Q : Plane K) (f g : K[X]) (u L : K) :=
  GD.Terminal 3 4 9 2 31 (initialCol P 1 2 27) (initialCol Q 1 2 36) f g u L

omit [IsAlgClosed K] in
theorem leading (t : Tie P Q 3 4 9 1 2) (h : End P Q f g u L) (hk : GD.Jet 1 3 31 f k)
    (hv : Value P (y K^j*Q) 27 128 i v) (hi : i < 10) (he : 2*i = 10+j) :
    v = u*k.coeff i := by
  have hy := MomentOrder.y_lead K 1 2 j
  obtain ⟨hb,hb'⟩ := hy.1.initial_mul t.second
  obtain ⟨T,hT,hr,hd⟩ := hv.leading (by decide) t.ap t.bp t.first hb (by omega) (by omega) h.da
  rw [hb',hy.2] at hd
  have ha : Amplitude (initialCol P 1 2 27) (X^j*initialCol Q 1 2 36) v := by
    refine ⟨T,?_,?_,hd⟩
    · rw [h.da]
      by_cases ht : T = 0
      · rw [ht,natDegree_zero]; decide
      exact (natDegree_lt_iff_degree_lt ht).mpr hT
    rw [← coeff_natDegree,h.da]
    exact hr
  have hh := h.amplitude (j := 1) (p := 1) (w := j) (d := i) (e := 1)
    (by decide) (by omega) (by omega) rfl (by omega) (by simpa using ha) (hk.lower (by omega))
  rw [pow_one,pow_one,show u^4/u^3 = u by field_simp [h.unit]] at hh
  exact hh

theorem Marked.moments {B : Plane K} {M : ℕ → K[X]} (h : Marked P Q F J)
    (t : Tie P Q 3 4 9 1 2) (e : End P Q f g u L) (hk : GD.Jet 1 3 31 f k)
    (ht : Minors.Table P Q B 45 128 5 M) (hb : border B = border P) :
    ∃ l : ℕ → K, (∀ i < 10, l i = k.coeff i) ∧
      ∀ j ≤ 10, At (10+j) (expand K 2 (M j)) (u*moment l j) := by
  let l : ℕ → K := fun i => if i < 10 then k.coeff i else (M 10).coeff 10 / u
  have hl (i) (hi : i < 10) : l i = k.coeff i := ite_eq_left hi
  refine ⟨l,hl,fun j hj => ?_⟩
  have hp (i) (hi : i < 10) : Value P (y K^j*Q) 27 128 i ((M j).coeff i) := by
    obtain ⟨S,hs,hw⟩ := ht j hj
    rw [← hw,slice_coeff]
    exact h.pick hs hb hi
  apply at_expansion
  · intro i hi
    have hb := ((MomentOrder.y_lead K 1 2 j).1.initial_mul t.second).1
    exact (hp i (by omega)).early (by decide) t.ap t.bp t.first hb (by omega) (by omega)
  intro i hi
  by_cases he : i < 10
  · rw [hl _ he]
    exact leading t e hk (hp _ he) he hi
  have hi' : i = 10 := by omega
  have hj' : j = 10 := by omega
  rw [hi',hj']
  simp only [l,lt_self_iff_false,ite_false,mul_div_cancel₀ _ e.unit]

end J2.ThreeFortyFour.Nine
