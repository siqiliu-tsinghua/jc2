module

public import J2.ThreeEightyFour.AtlasDiskLift
import J2.Approx.Free
import J2.Approx.Unit

/-! # The first four square-root rows on the two children -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open Polynomial Residue Cover Cluster Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V R G W : Plane K} {f L : K[X]} {a b c J z w v : K} {i j k m n r s : ℕ}

variable {d t : K} {g : K[X]}

omit [CharZero K] [IsAlgClosed K] in
theorem pair_dvd (he : t ≠ d) (ht : 3 ≤ g.rootMultiplicity t)
    (hd : 1 ≤ g.rootMultiplicity d) : (X-C t)^3*(X-C d) ∣ g := by
  have hc := isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr he))
  have h₁ := (pow_dvd_pow (X-C t) ht).trans (pow_rootMultiplicity_dvd g t)
  have h₂ := (pow_dvd_pow (X-C d) hd).trans (pow_rootMultiplicity_dvd g d)
  simpa only [pow_one] using hc.pow.mul_dvd h₁ h₂

omit [CharZero K] [IsAlgClosed K] in
theorem front_shape (h : Face 2 3 4 6 4 P Q f J) (ht : f.rootMultiplicity t = 3)
    (hd : f.rootMultiplicity d = 1) : f = (X-C t)^3*(X-C d) := by
  have he : t ≠ d := fun e => by rw [e,hd] at ht; contradiction
  have hm := (monic_X_sub_C t).pow 3
  have hn := monic_X_sub_C d
  exact eq_of_monic_of_dvd_of_natDegree_le (hm.mul hn) h.monic (pair_dvd he ht.ge hd.ge)
    (by rw [h.degree,natDegree_mul hm.ne_zero hn.ne_zero,natDegree_pow,
      natDegree_X_sub_C,natDegree_X_sub_C])

theorem front_lift (h : Face 2 3 4 6 4 P Q f J) (ht : f.rootMultiplicity t = 3)
    (hd : f.rootMultiplicity d = 1) :
    ∃ S, border S = f ∧ x K^4 ∣ P-S^2 := by
  have he : t ≠ d := fun e => by rw [e,hd] at ht; contradiction
  have h₁ := terminal_three h ht
  obtain ⟨U,V,path,h₂,tie⟩ := (h.chart hd (by decide)).forced (by decide +kernel)
    (by decide : Nat.Coprime 7 2) rfl
  refine Approx.lift_free (by decide) h.first ?_
  intro q g hq hr
  rw [show 2-1 = 1 by decide,pow_one,front_shape h ht hd]
  apply pair_dvd he
  · have hh := hr.order (by decide) (by decide : 0 < 3)
      (Shifts.refl (P := center t P) (Q := center t Q) (r := 2) (s := 3) (c := 6) (k := 3))
      (h.chart ht (by decide)).first h₁.first (by decide)
    omega
  · have hh := hr.order (by decide) (by decide : 0 < 1) path h₂.first tie.first (by decide)
    omega

theorem Stage.rays (h : Stage P Q f L J [4,2]) (p : Places f L z v) :
    ∃ t d : K, d ≠ 0 ∧ RayData (tilt t (center z P)) 2 d ∧
      RayData (tilt t (center z Q)) 3 d ∧
      ∃ S, (border S).natDegree = 4 ∧ x K^4 ∣ focus 1 1 8 (center z P)-S^2 := by
  obtain ⟨u,α,β,j,t,d,g,hα,hβ,ht,hd,hg⟩ := h.four p
  have tie := terminal_three hg ht
  have he := front_shape hg ht hd
  obtain ⟨S,hS,T,hT⟩ := front_lift hg ht hd
  refine ⟨t,d-t,sub_ne_zero.mpr (by intro e; rw [e,ht] at hd; contradiction),
    ray_data u.first hα hg.first he tie.first,ray_data u.second hβ hg.second he tie.second,?_⟩
  obtain ⟨l,hl⟩ := IsAlgClosed.exists_pow_nat_eq α⁻¹ (by decide : 0 < 2)
  have hn : l ≠ 0 := fun e => inv_ne_zero hα (by rw [← hl,e]; simp)
  refine ⟨MvPolynomial.C l*S,by rw [map_mul,border_C,hS,natDegree_C_mul hn,hg.degree],
    MvPolynomial.C α⁻¹*T,?_⟩
  rw [mul_pow,← map_pow,hl,mul_left_comm,← hT,mul_sub,← mul_assoc,
    ← map_mul,inv_mul_cancel₀ hα,map_one,one_mul]

end J2.ThreeEightyFour.Atlas
