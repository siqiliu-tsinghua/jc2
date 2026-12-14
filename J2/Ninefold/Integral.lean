module

public import J2.Ninefold.Factors
public import J2.ClockReduction.Double
public import J2.Good.IntegralJet
public import J2.Good.Newton

/-! # Integral positions and simultaneous dilation of the two corner polynomials -/

@[expose] public section
noncomputable section
namespace J2.Ninefold
open Polynomial GD ClockReduction Good IsLocalRing

open scoped Classical

variable {K ι : Type*} [Field K] {s : Finset ι} {m n : ι → ℕ} {o : ι}
    {f g : Polynomial K} {L : K}

structure Model {R : Type*} [CommRing R] (F G : Polynomial R) : Prop where
  first : F.natDegree ≤ 9
  second : G.natDegree ≤ 13
  left : F.coeff 0 = 1
  right : G.coeff 0 = 1
  agree : Agree 22 (G^2) (F^3)

theorem dilate_factors {x y : ι → K} {d : K} (h : ∀ i ∈ s, x i*d = y i) (m : ι → ℕ) :
    dilate d (factors s x m) = factors s y m := by
  rw [factors,map_prod,factors]
  apply Finset.prod_congr rfl
  intro i hi
  rw [map_pow,map_sub,map_one,map_mul,dilate_C,dilate_X,← mul_assoc,← map_mul,h i hi]

variable {A : ValuationSubring K} {y : ι → A} {c : A}

theorem translate_signed {w : ι → ℤ} (h : Signed s y w c (C 1)) (o : ι) :
    Signed s (fun i => y i-y o) w c (C 1) := by
  intro i hi
  simpa only [gap,sub_sub_sub_cancel_right,eval_C] using h i hi

theorem Corner.integral [IsAlgClosed K] (h : Corner f g L) (A : ValuationSubring K) :
    ∃ (d : K) (s : Finset K) (m n : K → ℕ) (y : K → A) (c : A),
      d ≠ 0 ∧ 0 ∈ s ∧ s.card = 23 ∧
      (∑ i ∈ s, m i) = 9 ∧ (∑ i ∈ s, n i) = 13 ∧
      (factors s y m).map A.subtype = dilate d f ∧
      (factors s y n).map A.subtype = dilate d g ∧
      y 0 = 0 ∧ c ≠ 0 ∧ Set.InjOn y s ∧ Spread s (red y) ∧
      Signed s y (weight m n 0) c (C 1) := by
  obtain ⟨s,m,n,ho,hs,hm,hn,hf,hg,ht⟩ := h.positions
  obtain ⟨y,a,d,c,hd,he,hc,hi,hy,hw⟩ :=
    ht.normalize h.nz A (by omega) (fun _ _ _ _ h => h)
  let x := fun i => y i-y 0
  have hx (i) (hh : i ∈ s) : id i * d⁻¹ = (A.subtype ∘ x) i := by
    rw [Function.comp_apply,show x i = _ from rfl,map_sub,← div_eq_mul_inv,
      div_eq_iff hd]
    have h₀ := he 0 ho
    simp only [id_eq] at h₀
    linear_combination he i hh-h₀
  refine ⟨d⁻¹,s,m,n,x,c,inv_ne_zero hd,ho,hs,hm,hn,?_,?_,sub_self _,hc,?_,?_,
    translate_signed hw _⟩
  · rw [hf,dilate_factors hx,factors_map]
  · rw [hg,dilate_factors hx,factors_map]
  · exact fun i h₁ j h₂ e => hi h₁ h₂ (by simpa [x] using e)
  obtain ⟨i,h₁,j,h₂,he⟩ := hy
  exact ⟨i,h₁,j,h₂,by simpa [red,x] using he⟩

theorem Corner.model [CharZero K] (h : Corner f g L) {F G : Polynomial A} {d : K}
    (hf : F.map A.subtype = dilate d f) (hg : G.map A.subtype = dilate d g) :
    Model F G := by
  have hj := jet_dilate h.jet d
  refine ⟨?_,?_,?_,?_,Agree.of_map A.subtype A.subtype_injective ?_⟩
  · rw [← natDegree_map_eq_of_injective A.subtype_injective,hf]
    exact (stretch_degree d f).trans h.first
  · rw [← natDegree_map_eq_of_injective A.subtype_injective,hg]
    exact (stretch_degree d g).trans h.second
  · apply A.subtype_injective
    rw [← coeff_map,hf,coeff_zero_eq_eval_zero,hj.base,map_one]
  · apply A.subtype_injective
    rw [← coeff_map,hg,coeff_zero_eq_eval_zero,hj.value,map_one]
  rw [Polynomial.map_pow,Polynomial.map_pow,hf,hg]
  exact hj.congr

theorem Model.stretch {R : Type*} [CommRing R] {F G : Polynomial R}
    (h : Model F G) (a : R) : Model (Good.stretch a F) (Good.stretch a G) := by
  refine ⟨(stretch_degree ..).trans h.first,(stretch_degree ..).trans h.second,?_,?_,?_⟩
  · rw [stretch_coeff,h.left,pow_zero,mul_one]
  · rw [stretch_coeff,h.right,pow_zero,mul_one]
  simpa only [map_pow] using agree_stretch h.agree a

end J2.Ninefold
