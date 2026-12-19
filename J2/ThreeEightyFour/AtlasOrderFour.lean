module

public import J2.ThreeEightyFour.AtlasChildren
import J2.Approx.Balanced
import J2.Approx.Window
import J2.Approx.Unit

/-! # Orders of the first error at the two orbits on the covering disk -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open Polynomial Residue Cover Cluster Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V R G W : Plane K} {f L : K[X]} {a b c J z w v : K} {i j k m n r s : ℕ}

variable {g : K[X]}

theorem Stage.order_two (h : Stage P Q f L J [4,2]) (p : Places f L z v)
    (hr : PowerRow 2 (y K^16*P) i g) (hi : i ≤ 8) :
    2 ≤ g.rootMultiplicity v := by
  obtain ⟨U,V,path,hb,t⟩ := (h.chart p.light (by decide)).forced
    (by decide +kernel) (by decide : Nat.Coprime 11 3) rfl
  have he := hr.order_unit (by decide) (by decide : 0 < 2)
    path hb.first t.first (by decide) (by simp [p.vn])
  omega

omit [CharZero K] [IsAlgClosed K] in
theorem weighted_lift (hz : z ≠ 0) (hp : Bound (inward 1 1) P (-8))
    (hu : (border U).natDegree = 4) (hd : x K^4 ∣ focus 1 1 8 P-U^2) :
    ∃ R, (border R).natDegree = 4 ∧
      x K^4 ∣ focus 1 1 8 ((y K+MvPolynomial.C z)^16*P)-R^2 := by
  let A := y K+MvPolynomial.C z
  have ha : Bound (inward (↑(1:ℕ)) (↑(1:ℕ))) A (-((↑(1:ℕ):ℤ)*(↑(0:ℕ):ℤ))) :=
    ((bound_y K _).mono (by decide)).add (bound_C _ _)
  have hb : Bound (inward (↑(1:ℕ)) (↑(1:ℕ))) (A^16) (-((↑(1:ℕ):ℤ)*(↑(0:ℕ):ℤ))) := by
    simpa using ha.pow 16
  have hc : Bound (inward (↑(1:ℕ)) (↑(1:ℕ))) P (-((↑(1:ℕ):ℤ)*(↑(8:ℕ):ℤ))) := hp
  have he : border (focus 1 1 0 A) = C z := by
    have hx : y K = MvPolynomial.monomial (idx 0 1) (1:K) := by simp [monomial_pair]
    simp [focus,A,hx,reindex_C,reindex_term,wt_inward]
  refine ⟨focus 1 1 0 A^8*U,?_,?_⟩
  · rw [map_mul,map_pow,he,← map_pow,natDegree_C_mul (pow_ne_zero 8 hz),hu]
  · change x K^4 ∣ focus 1 1 (0+8) (A^16*P)-(focus 1 1 0 A^8*U)^2
    rw [hb.focus_mul hc,show focus 1 1 0 (A^16) = focus 1 1 0 A ^ 16 from ha.focus_power 16,
      mul_pow,← pow_mul,show 8*2 = 16 by decide,← mul_sub]
    exact dvd_mul_of_dvd_right hd _

theorem Stage.order_four (h : Stage P Q f L J [4,2]) (p : Places f L z v)
    (hu : (border U).natDegree = 4) (hd : x K^4 ∣ focus 1 1 8 (center z P)-U^2)
    (hr : PowerRow 2 (y K^16*P) i g) (hi : i ≤ 8) :
    4 ≤ g.rootMultiplicity z := by
  have hp := (h.chart p.heavy (by decide)).first
  have hw : Bound (inward 1 1) (center z P) (-8) := (h.four p).1.first
  obtain ⟨R,hR,hl⟩ := weighted_lift p.zn hw hu hd
  have h₀ := hr.at_center z
  rw [map_mul,map_pow,show center z (y K) = y K+MvPolynomial.C z from subst_y ..] at h₀
  have hn : (border ((y K+MvPolynomial.C z)^16)).eval 0 ≠ 0 := by simp [p.zn]
  have hs : Starts ((y K+MvPolynomial.C z)^16) 0 :=
    ⟨fun he => hn (by rw [he,eval_zero]),xt_zero hn⟩
  have ht : Starts ((y K+MvPolynomial.C z)^16 * center z P) (2*4) := hs.mul hp
  rw [rootMultiplicity_eq_natTrailingDegree]
  exact h₀.order_of_lift (a := 1) (b := 1) (by decide) (by decide : 0 < 4)
    (by decide) (by decide) (by decide) ht ((nonpos _ 1 1).mul hw) hR hl (by omega)

end J2.ThreeEightyFour.Atlas
