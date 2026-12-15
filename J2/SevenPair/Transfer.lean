module

public import J2.SevenPair.Finite
public import J2.SevenPair.Place
public import J2.Good.Polynomial

/-! # Specializing the two characteristic-zero angles at the same place -/

@[expose] public section
noncomputable section
namespace J2.SevenPair.Reduction
open Check.Horner Good IsLocalRing Angle

variable {K : Type*} [Field K] {A : ValuationSubring K} [CharP (ResidueField A) 71]
    {X Y r u : K} {x y t : ResidueField A}

theorem at_angle (A : ValuationSubring K) [CharP (ResidueField A) 71] (h : val X phi = 0) :
    ∃ x, Red A X x ∧ val x phi = 0 := by
  apply reduce_root h
  have he : val (0:ZMod 71) phi.reverse ≠ 0 := by decide +kernel
  let : _root_.Fact (Nat.Prime 71) := ⟨by decide⟩
  let g := ZMod.castHom (dvd_refl 71) (ResidueField A)
  have hn := (map_ne_zero_iff g g.injective).mpr he
  rwa [map_val,map_zero] at hn

theorem quot_red (h : Red A X x) (l : List ℤ) (n : ℕ) (hn : ¬71 ∣ n) :
    Red A (val X l/n) (val x l/n) := by
  have hd : (n : ResidueField A) ≠ 0 := by rwa [Ne,CharP.cast_eq_zero_iff _ 71]
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact (red h l).mul ((Red.nat A n).inv hd)

theorem amp_red (h : Red A X x) : Red A (Angle.amp X) (Angle.amp x) := by
  simpa only [Angle.amp,Nat.cast_ofNat] using quot_red h ampCoeffs 9 (by decide)

theorem six_red (h : Red A X x) : Red A (Angle.six X) (Angle.six x) := by
  simpa only [Angle.six,Nat.cast_ofNat] using quot_red h sixCoeffs 2188898209241331355143381343820625 (by decide)

theorem source_red (h : Red A X x) : Red A (Angle.source X) (Angle.source x) := by
  simpa only [Angle.source,Nat.cast_ofNat] using quot_red h sourceCoeffs 1160514032390494951199654545196535 (by decide)

theorem drift_red (h : Red A X x) : Red A (Angle.drift X) (Angle.drift x) := by
  simpa only [Angle.drift,Nat.cast_ofNat] using quot_red h driftCoeffs 6917709749510703892500822442350151923750 (by decide)

theorem variation_red (h : Red A X x) : Red A (Angle.variation X) (Angle.variation x) := by
  simpa only [Angle.variation,Nat.cast_ofNat] using quot_red h variationCoeffs 626125351334699678360971153041318441936702161812500 (by decide)

theorem scale_red (hr : Red A r 8) (hx : Red A X x) (hy : Red A Y y)
    (hf : val y phi = 0) (h : sameSource X Y r u) :
    ∃ t, Red A u t ∧ sameSource x y 8 t := by
  have hn : (8:ResidueField A) ≠ 0 := by
    exact (show (↑(8:ℕ) : ResidueField A) ≠ 0 by rw [Ne,CharP.cast_eq_zero_iff _ 71]; decide)
  have hu := mul_ne_zero (pow_ne_zero 8 hn) (source_ne hf)
  have hg := (hr.pow 8).mul (source_red hy)
  have he : (r^8*Angle.source Y)*u^11 = Angle.source X := by
    rw [sameSource] at h
    rw [h]; ring
  have hv := (source_red hx).solve hg hu he (mul_div_cancel₀ _ hu)
  obtain ⟨t,ht,hpow⟩ := hv.root (by decide)
  refine ⟨t,ht,?_⟩
  unfold sameSource
  rw [hpow,mul_right_comm,mul_div_cancel₀ _ hu]

theorem pole_red (hr : Red A r 8) (hx : Red A X x) (hy : Red A Y y) (ht : Red A u t) :
    Red A (pole X Y r u) (pole x y 8 t) :=
  (six_red hx).add (((hr.pow 2).mul (ht.pow 3)).mul (six_red hy))

theorem cubic_red (hr : Red A r 8) (hx : Red A X x) (hy : Red A Y y) (ht : Red A u t) :
    Red A (cubic X Y r u) (cubic x y 8 t) := by
  have h₂ := Red.ofNat A 2
  have h₄ := Red.ofNat A 4
  have h₁ := Red.one A
  have hl := (((hr.sub h₄).mul (amp_red hx)).add
    (((h₂.mul hr).mul (ht.pow 2)).mul (amp_red hy)))
  have hm := (((((h₄.mul hr).sub h₁).mul hr).mul (ht.pow 3)).mul (amp_red hy)).sub
    (((h₂.mul hr).mul ht).mul (amp_red hx))
  exact ((((drift_red hx).pow 2).mul (variation_red hy)).mul hl).sub
    ((((drift_red hy).pow 2).mul (variation_red hx)).mul hm)

theorem exclude (hr : Red A r 8) (h : Input r X Y u) : False := by
  obtain ⟨x,hx,hp⟩ := at_angle A h.left
  obtain ⟨y,hy,hq⟩ := at_angle A h.right
  obtain ⟨t,ht,hs⟩ := scale_red hr hx hy hq h.source
  refine impossible ⟨hp,hq,hs,?_⟩
  exact h.alternative.imp (pole_red hr hx hy ht).of_eq_zero (cubic_red hr hx hy ht).of_eq_zero

theorem no_pair [CharZero K] [IsAlgClosed K] {P Q : Plane K} {f : Polynomial K} {J : K}
    (h : Pair P Q f J)
    (ht : (∃ W, Residue.Poly P Q 45 W ∧ W.coeff 6 = 0) ∨ Regular P Q f J) : False := by
  obtain ⟨a,d⟩ := h.factor
  obtain ⟨A,hA,hr⟩ := d.specialize h
  obtain ⟨_,_,_,g⟩ := h.input d ht
  exact exclude hr g

end J2.SevenPair.Reduction
