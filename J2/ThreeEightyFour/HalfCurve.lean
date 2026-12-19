module

public import J2.ThreeEightyFour.HalfBend
public import J2.TwentyThree.Mother

/-! # The ratio of the two changes of coordinates at the marked root -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Half
open Polynomial Good GD

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {f g l A B U V T : K[X]} {a b c d u v : K}

structure Curve (H : K[X]) (u v : K) : Prop where
  first : 45*H.coeff 23*u = 2*H.coeff 24
  second : H.coeff 23*(270*u^2+22*v) = H.coeff 25

structure Mark (H : K[X]) : Prop where
  degree : H.natDegree = 28
  root : H.rootMultiplicity 0 = 23
  light : ∀ z, z ≠ 0 → H.rootMultiplicity z ≤ 3
  clock : ∃ L, Clock 3 12 H L 1

variable {H : K[X]} (D : ValuationSubring K) {E : Type*} [Field E] [CharP E 19]
    [IsAlgClosed E] (φ : D →+* E)

omit [CharZero K] [IsAlgClosed K] in
theorem Mark.ne (h : Mark H) : H ≠ 0 := by
  intro e
  have := h.degree
  rw [e,natDegree_zero] at this
  contradiction

theorem Mark.cluster (h : Mark H) :
    ∃ (a : K) (W : Polynomial D) (y : E), y ≠ 0 ∧
      (∀ i, D.subtype (W.coeff i) = (H.coeff 23)⁻¹*H.coeff (i+23)*a^i) ∧
      W.map φ = linear y^5 := by
  obtain ⟨S,hs⟩ := h.clock
  have hw : Clock 1 4 H (C (3:K)*S) 1 := by
    refine ⟨by decide,by decide,hs.nz,hs.source,?_⟩
    have he := hs.eqn
    rw [derivative_C_mul,map_ofNat]
    norm_num at he ⊢
    linear_combination he
  obtain ⟨T,ht,hz⟩ := order_factor h.ne 0
  rw [map_zero,sub_zero,h.root] at ht
  obtain ⟨G,hf,hg,hd,dn,hdv,he⟩ :=
    TwentyThree.normalize_clock hw ht hz h.light (by rw [h.degree]; decide)
  rw [h.degree] at hd
  have ht' : (C (T.eval 0)⁻¹*T).natDegree = 5 := by
    rw [natDegree_C_mul (inv_ne_zero hz)]
    have hn : T ≠ 0 := by rintro rfl; simp at hz
    have hd' := h.degree
    rw [ht,natDegree_X_pow_mul _ hn] at hd'
    omega
  obtain ⟨a,W,_,hy,y,m,hn,hm,hm',hm'',hy'⟩ := TwentyThree.clock_scale D φ hf hg
    (by omega) dn hdv he
  rw [ht'] at hm''
  refine ⟨a,W,y,hn,?_,?_⟩
  · intro i
    rw [← coeff_map,hy,coeff_dilate,coeff_C_mul,ht,coeff_X_pow_mul,
      ← show 0+23 = 23 by rfl,coeff_X_pow_mul,
      coeff_zero_eq_eval_zero]
  rwa [show 4*m-19 = 5 by omega] at hy'

omit [IsAlgClosed E] in
private theorem image {R : Type*} [CommRing R] {x z : R} {y : E} (ψ : R →+* E)
    (hy : y ≠ 0) (h₁ : ψ x = 5*y) (h₂ : ψ z = 10*y^2) :
    ψ (88*x^2) ≠ 0 ∧ ψ (2025*z-1080*x^2) = 6*ψ (88*x^2) := by
  have hv : (19:E) = 0 := by exact_mod_cast CharP.cast_eq_zero E 19
  simp only [map_sub,map_mul,map_pow,map_ofNat,h₁,h₂]
  constructor
  · rw [show 88*(5*y)^2 = 15*y^2 by linear_combination 115*y^2*hv]
    have hn : (15:E) ≠ 0 := by
      simpa using (natCast_nonzero (K := E) (by decide : 0 < 15) (by decide : 15 < 19))
    exact mul_ne_zero hn (pow_ne_zero _ hy)
  linear_combination -1050*y^2*hv

theorem Mark.rescale (h : Mark H) (r : Curve H u v) :
    ∃ (d : K) (L M : D), D.subtype L = d*u^2 ∧ D.subtype M = d*v ∧
      φ L ≠ 0 ∧ φ M = 6*φ L := by
  obtain ⟨a,W,y,hy,he,hw⟩ := h.cluster D φ
  have hn : H.coeff 23 ≠ 0 := by
    obtain ⟨T,ht,hz⟩ := order_factor h.ne 0
    rw [map_zero,sub_zero,h.root] at ht
    rw [ht,← show 0+23 = 23 by rfl,coeff_X_pow_mul,
      coeff_zero_eq_eval_zero]
    exact hz
  have h₁ : D.subtype (W.coeff 1) = 45/2*u*a := by
    rw [he,pow_one]
    field_simp
    linear_combination -a*r.first
  have h₂ : D.subtype (W.coeff 2) = (270*u^2+22*v)*a^2 := by
    rw [he,show 2+23 = 25 by decide,← r.second,← mul_assoc,inv_mul_cancel₀ hn,one_mul]
  refine ⟨44550*a^2,88*(W.coeff 1)^2,2025*W.coeff 2-1080*(W.coeff 1)^2,?_,?_,?_⟩
  · rw [map_mul,map_ofNat,map_pow,h₁]; ring
  · simp only [map_mul,map_sub,map_ofNat,map_pow,h₁,h₂]; ring
  apply image φ hy <;> rw [← coeff_map,hw,Seventeen.linear_coeff] <;> norm_num [Nat.choose]

end J2.ThreeEightyFour.Half
