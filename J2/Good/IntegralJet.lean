module

public import J2.GD.Jet.Agree
public import J2.Good.Dilation

/-! # Integral representatives of quotients of normalized power series -/

@[expose] public section
noncomputable section
namespace J2.Good
open Polynomial

variable {A : Type*} [CommRing A] {q : ℕ} {f g : Polynomial A}

/-- A finite inverse exists over the coefficient ring itself. -/
theorem inverse_jet (hf : f.coeff 0 = 1) (q : ℕ) :
    ∃ u : Polynomial A, GD.Agree q (u*f) 1 := by
  have hd : X ∣ 1-f := X_dvd_iff.mpr (by rw [coeff_sub,coeff_one_zero,hf,sub_self])
  refine ⟨∑ i ∈ Finset.range q, (1-f)^i,?_⟩
  have he := geom_sum_mul_neg (1-f) q
  rw [sub_sub_cancel] at he
  rw [GD.Agree,he,sub_right_comm,sub_self,zero_sub]
  exact dvd_neg.mpr (pow_dvd_pow_of_dvd hd q)

theorem quotient_jet (hf : f.coeff 0 = 1) (q : ℕ) (g : Polynomial A) :
    ∃ u : Polynomial A, GD.Agree q (u*f) g := by
  obtain ⟨v,hv⟩ := inverse_jet hf q
  refine ⟨g*v,?_⟩
  rw [mul_assoc]
  simpa only [mul_one] using (GD.Agree.refl g).mul hv

theorem integral_jet {K : Type*} [Field K] (φ : A →+* K) (hf : f.coeff 0 = 1)
    {u : Polynomial K} (h : GD.Agree q (u*f.map φ) (g.map φ)) :
    ∃ U : Polynomial A, GD.Agree q (U.map φ) u := by
  obtain ⟨U,hU⟩ := quotient_jet hf q g
  have hh := hU.map φ
  rw [Polynomial.map_mul] at hh
  have he := hh.trans h.symm
  rw [GD.Agree,← sub_mul,mul_comm,GD.xpow_cancel (by
    rw [← coeff_zero_eq_eval_zero,coeff_map,hf,map_one]; exact one_ne_zero)] at he
  exact ⟨U,he⟩

/-- Dilation over a ring before mapping to either of its fibers. -/
def stretch (a : A) := compRingHom (C a*X)

theorem stretch_map {K : Type*} [Field K] (φ : A →+* K) (a : A) (f : Polynomial A) :
    (stretch a f).map φ = dilate (φ a) (f.map φ) := by
  change (f.comp _).map _ = (f.map _).comp _
  rw [map_comp,Polynomial.map_mul,map_C,map_X]

theorem stretch_coeff (a : A) (f : Polynomial A) (i : ℕ) :
    (stretch a f).coeff i = f.coeff i*a^i := by
  induction f using Polynomial.induction_on' with
  | add p q ih jh => rw [map_add,coeff_add,coeff_add,ih,jh,add_mul]
  | monomial j b =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow]
    change ((C b).comp _ * X.comp (C a*X)^j).coeff i = _
    rw [C_comp,X_comp,mul_pow,← mul_assoc,← map_pow,← map_mul,coeff_C_mul_X_pow,
      coeff_C_mul_X_pow]
    split
    · subst i; rfl
    · rw [zero_mul]

theorem stretch_degree (a : A) (f : Polynomial A) :
    (stretch a f).natDegree ≤ f.natDegree := by
  exact natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by
    rw [stretch_coeff,coeff_eq_zero_of_natDegree_lt hi,zero_mul]

theorem agree_stretch (h : GD.Agree q f g) (a : A) :
    GD.Agree q (stretch a f) (stretch a g) :=
  GD.Agree.of_coeff fun i hi => by rw [stretch_coeff,stretch_coeff,h.coeff hi]

end J2.Good
