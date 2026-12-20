module

public import J2.ThreeEightyNine.FiveChart

/-! # Detecting third order contact from three successive zero moments -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue Minors Hankel

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f : K[X]} {T : ℕ → Plane K} {A z u v : K} {G : Plane K} {i j k : ℕ} {c d : K}

omit [CharZero K] [IsAlgClosed K] in
theorem chart_x (z c d : K) : chart z c d (x K) = x K := by
  simp [chart,zoom,move5,center]

omit [CharZero K] [IsAlgClosed K] in
theorem chart_C (z c d b : K) : chart z c d (MvPolynomial.C b) = MvPolynomial.C b := by
  simp [chart,zoom,move5,center]

omit [CharZero K] [IsAlgClosed K] in
theorem chart_border (z c d : K) (G : Plane K) :
    border (chart z c d G) = C ((border G).eval z) := by
  unfold chart move5
  simp only [AlgHom.comp_apply,zoom_border (by decide : 0 < 3) (by decide : 0 < 1),
    border_subst,border_center]
  simp [shiftY]

omit [CharZero K] [IsAlgClosed K] in
theorem chart_step (hi : i < 3) (hg : x K^i ∣ chart z c d G) :
    ∃ b : K, x K^(i+1) ∣ chart z c d (G+MvPolynomial.C b*x K^i) := by
  obtain ⟨H,hh⟩ := hg
  have hc : border H = C ((border H).coeff 0) := by
    ext j
    by_cases hj : j = 0
    · simp [hj]
    rw [coeff_C,ite_eq_right hj,border_coeff]
    change entry H 0 j = 0
    rw [← entry_pad H 0 j i,← hh,← slice_coeff]
    change (slice (zoom 3 1 (move5 z c d G)) j).coeff (0+i) = 0
    rw [slice_zoom]
    exact X_pow_dvd_iff.mp (dvd_mul_right _ _) _ (show 0+i < 3*j by omega)
  refine ⟨-((border H).coeff 0),?_⟩
  rw [map_add,map_mul,map_pow,chart_x,chart_C,hh,mul_comm (MvPolynomial.C _),
    ← mul_add,pow_succ]
  exact mul_dvd_mul_left _ (x_dvd (by rw [map_add,border_C,map_neg,← hc,add_neg_cancel]))

namespace Five

theorem lift (g : Five P Q R T f J A) (hi : i < 3)
    (hg : ∀ z : K, z^5 = A → ∀ c d : K, Deep P z c d → x K^i ∣ chart z c d G)
    (ht : ∀ z : K, z^5 = A → Tested P Q 5 (selector z * G) (1902+i) 0)
    (hz : z^5 = A) (hd : Deep P z c d) : x K^(i+1) ∣ chart z c d G := by
  obtain ⟨b,hb⟩ := chart_step hi (hg z hz c d hd)
  have hs := (ht z hz).add ((g.select z).pad b i)
  rw [show selector z * G + MvPolynomial.C b*(x K^i*selector z) =
    selector z * (G + MvPolynomial.C b*x K^i) by ring] at hs
  have hv := g.short_zero (j:=i+1) hs (by omega) (by omega) (by
    intro u hu
    by_cases he : u = z
    · subst u
      exact ⟨c,d,hd,by rw [map_mul]; exact dvd_mul_of_dvd_right hb _⟩
    obtain ⟨a,l,hl⟩ := g.depth hu
    refine ⟨a,l,hl,?_⟩
    rw [map_mul,pow_succ']
    apply mul_dvd_mul
    · apply x_dvd
      rw [chart_border,selector_zero (hu.trans hz.symm) he,map_zero]
    · rw [map_add,map_mul,map_pow,chart_x]
      exact dvd_add (hg u hu a l hl) (dvd_mul_left _ _))
  have hn : z ≠ 0 := fun h => g.ne (by rw [← hz,h]; norm_num)
  rw [zero_add] at hv
  have he := (mul_eq_zero.mp hv).resolve_right (mul_ne_zero (pow_ne_zero _ hn) g.toThree.seed)
  simpa only [he,map_zero,zero_mul,add_zero] using hb

theorem contact (g : Five P Q R T f J A)
    (ht : ∀ i < 3, ∀ z : K, z^5 = A → Tested P Q 5 (selector z * G) (1902+i) 0)
    (hz : z^5 = A) (hd : Deep P z c d) : x K^3 ∣ chart z c d G := by
  have h (i : ℕ) (hi : i ≤ 3) :
      ∀ z : K, z^5 = A → ∀ c d : K, Deep P z c d → x K^i ∣ chart z c d G := by
    induction i with
    | zero => simp
    | succ i ih =>
      intro z hz c d hd
      exact g.lift hi (ih (by omega)) (ht i hi) hz hd
  exact h 3 le_rfl z hz c d hd

end Five

end J2.ThreeEightyNine.Eights
