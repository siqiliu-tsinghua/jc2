module

public import J2.TwentyOne.Five
public import J2.Residue.FirstMoment
public import J2.Path.Covered

/-! # A linear weight separating the three conjugate terminal points of order five -/

@[expose] public section
noncomputable section
namespace J2.ThreeTwentyNine
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V T W G : Plane K} {J u v w p q z a b l : K}
    {f g L : K[X]} {D c m n i j k N : ℕ}


namespace RamifiedFive

open MvPolynomial in
omit [CharZero K] [IsAlgClosed K] in
theorem weight (a b : K) :
    Bound (mixed 10 3) (cubicWeight 0 a b) 1 ∧
    reindex (mixed 10 3) 1 1 (cubicWeight 0 a b) =
      y K-MvPolynomial.C a*x K^10-MvPolynomial.C b*x K^4 := by
  rw [cubicWeight,mul_sub,map_zero,sub_zero]
  constructor
  · exact (((((bound_x _ _).pow 3).mul (bound_y _ _)).mono (by decide)).sub
      ((((bound_x _ _).pow 3).mul (bound_C _ _)).mono (by decide))).sub
        (((bound_x _ _).C_mul _).mono (by decide))
  rw [show x K^3*y K = monomial (idx 3 1) 1 by simp [monomial_pair],
    show x K^3*MvPolynomial.C a = monomial (idx 3 0) a by simp [monomial_pair,mul_comm],
    show MvPolynomial.C b*x K = monomial (idx 1 0) b by simp [monomial_pair]]
  simp only [map_sub,reindex_term]
  norm_num [wt_idx,monomial_pair]

theorem terminal (h : Chart (center z P) (center z Q) 2 3 27 7 5) (hz : z ≠ 0)
    (hv : Value (center z P) (center z ((y K-MvPolynomial.C a*x K^10-MvPolynomial.C b*x K^4)*Q))
      10 256 32 0) : False := by
  obtain ⟨U,V,path,h',t⟩ :=
    h.forced (by decide +kernel) (by decide : Nat.Coprime 16 3) rfl
  have ha := h'.first.column_degree t.ap t.bp t.first
  have hb := h'.second.column_degree t.ap t.bp t.second
  obtain ⟨J,hn,hj⟩ := h'.equation
  have he := t.end_eqn hj (d := 1) rfl (by decide) rfl
  obtain ⟨α,T,hh⟩ := path.carry
  obtain ⟨R,hr,he',hd⟩ := hh.leading hv (by decide) t.ap t.bp t.first t.second
    (d := 0) (by rw [pow_zero,one_mul]) rfl (by decide) ha
  have ht : border (test 16 3 z α (zoom 16 3 T) (y K-MvPolynomial.C a*x K^10-MvPolynomial.C b*x K^4)) = C z := by
    simp [test,border_x]
  rw [ht] at hd
  apply NinetyNine.Eight.no_short_bound (m := 5) (l := 3) (by decide) (by decide)
    (by decide) ha hb (J := 3*J) (by simp [hn]) (R := C z⁻¹*R)
  · simp only [Nat.cast_ofNat,Nat.cast_one,div_one] at he
    exact (by simpa [initialCol,mul_assoc,mul_left_comm,mul_comm] using he)
  · rw [natDegree_C_mul (inv_ne_zero hz)]
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rcases (show i = 9 ∨ 10 ≤ i by omega) with rfl|hl
    · exact he'.trans (zero_mul _)
    exact (degree_lt_iff_coeff_zero R 10).mp hr i hl
  · simpa only [mul_sub,← mul_assoc,← map_mul,inv_mul_cancel₀ hz,map_one,one_mul]
      using! dvd_mul_of_dvd_right hd (C z⁻¹)

end RamifiedFive

theorem twentyNinth (g : Routed P Q H z 2 3 81 27 81 27 10 3 27 7 5 ⟨81,27,[]⟩) : False := by
  obtain ⟨T,δ,hh,hs,hw⟩ := fifth_left_input (b := 27) g (by decide)
    (by decide +kernel) (by decide +kernel)
  obtain ⟨U,V,B,W,J,d,hf,hp,hb,hv,hU,hV⟩ := fifth_left_series g.toBranch hh hs hw 0
    (by decide : 0 < 1) (fun d => (RamifiedFive.weight δ d).1) (F := 82) rfl (e := 38) rfl
    (by decide : 32 < 256) (by decide)
  rw [pow_one] at hp hV
  obtain ⟨t,ht,ho,hl⟩ := g.toBranch.orbit_bound (l := 3) (by decide) (by decide +kernel)
  have hz := (rootMultiplicity_pos hf.monic.ne_zero).mp (Cover.positive_zero g.toBranch).1
  have h₀ := Cover.orbit_zero hp (hb.trans hf.first) hf.monic hf.degree hz (by decide)
    hU hV (by decide) (a := 1) (by decide) (i := 32) (by decide) (by decide) (by decide)
    ht (ho t rfl) ho (by
      intro w hk hn v
      rintro ⟨_,_,hr,hu,he⟩
      have hl' := hl w hn
      by_contra hne
      have := hr.power_weight (by omega) hu (by decide : 32+2*(2*27) < 256)
        (he.trans_ne hne) ((hf.source.multiple _).centered w) (by omega)
      norm_num at this
      omega) hv
  rw [Nat.cast_ofNat,Nat.cast_ofNat,(RamifiedFive.weight δ d).2] at h₀
  exact RamifiedFive.terminal (hf.chart (ho t rfl) (by decide)) ht h₀

end J2.ThreeTwentyNine
