module

public import J2.Eleven.Cube
public import J2.GD.Reflection
public import J2.Poles.EndForm

/-! # Passing from the terminal Wronskian to the heavy residue -/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.Eleven
open Good

variable {K : Type*} [Field K] {f g l : Polynomial K} {A B T R : Polynomial K} {u L : K}
variable [CharZero K]

theorem corner_of_end (h : EndForm 3 4 11 4 A B u L) (hu : u ≠ 0) (hL : L ≠ 0) :
    ∃ f g, Corner f g ∧ GD.Reflected 4 33 A (u^3) f ∧ GD.Reflected 4 44 B (u^4) g := by
  obtain ⟨f,hf⟩ := GD.reflected (by decide : 0 < 4) h.da.le (pow_ne_zero _ hu) h.leadA h.first
  obtain ⟨g,hg⟩ := GD.reflected (by decide : 0 < 4) h.db.le (pow_ne_zero _ hu) h.leadB h.second
  have he := hf.bracket hg (pow_ne_zero _ hu) (pow_ne_zero _ hu) (by decide)
    h.da.le h.db.le (by decide : 4*(3*11) = 3*(4*11)) (by decide : 4*19+1 = 3*11+4*11) h.eqn
  have hc : L/(u^3*u^4*(↑(4:ℕ):K)) ≠ 0 := div_ne_zero hL (mul_ne_zero
    (mul_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ hu)) (by norm_num))
  have hd := GD.theta_le 4 3 f g
  rw [he,natDegree_C_mul hc,natDegree_X_pow] at hd
  have h₁ := hf.low
  have h₂ := hg.low
  refine ⟨f,g,⟨hf.base,hg.base,by omega,by omega,_,hc,?_⟩,hf,hg⟩
  rw [GD.theta_eq] at he
  push_cast at he ⊢
  apply mul_left_cancel₀ X_ne_zero
  linear_combination he

theorem Corner.ratio_jet (h : Corner f g) (hl : GD.Jet 1 3 4 f l) :
    X^4 ∣ g-f*l := by
  have hx : GD.Jet 4 3 4 f (f*l) := by
    refine ⟨by decide,hl.base,by rw [eval_mul,hl.base,hl.value,one_mul],?_⟩
    rw [mul_pow,show f^4 = f^3*f^1 by ring,← mul_sub]
    exact dvd_mul_of_dvd_right hl.agree _
  exact (hx.compare h.jet.value).mp (h.jet.lower (by decide))

theorem high_remainder (h : EndForm 3 4 11 4 A B u L) (hu : u ≠ 0) (hL : L ≠ 0)
    (hr : R.natDegree ≤ 31) (hd : A ∣ B-R) :
    ∃ f g l : Polynomial K, Corner f g ∧ GD.Jet 1 3 4 f l ∧ l.coeff 3 = 0 := by
  obtain ⟨f,g,hc,hf,hg⟩ := corner_of_end h hu hL
  obtain ⟨l,hl⟩ := GD.jet_exists 1 4 (by decide : 0 < 3) hc.jet.base
  obtain ⟨T,hT⟩ := hd
  have ht : T.natDegree ≤ 11 := by
    by_cases hn : T = 0
    · rw [hn,natDegree_zero]; decide
    have ha : A ≠ 0 := fun he => by have := h.da; rw [he,natDegree_zero] at this; omega
    have hh := natDegree_sub_le B R
    rw [hT,natDegree_mul ha hn,h.da,h.db] at hh
    omega
  have he := congrArg (reflect (33+11)) hT
  rw [reflect_sub,reflect_mul _ _ h.da.le ht,hf.eqn,hg.eqn] at he
  have hd' : X^13 ∣ reflect (33+11) R := by
    apply X_pow_dvd_iff.mpr
    intro d hd
    rw [coeff_reflect,revAt_le (by omega)]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hj := map_dvd (expand K 4) (hc.ratio_jet hl)
  rw [map_pow,expand_X,← pow_mul,map_sub,map_mul] at hj
  let t := reflect 11 T
  have h₀ : (C (u^3)*expand K 4 f).eval 0 ≠ 0 := by
    rw [eval_mul,eval_C,← coeff_zero_eq_eval_zero,coeff_expand (by decide : 0 < 4)]
    simpa [hc.f0] using pow_ne_zero 3 hu
  have hz : X^13 ∣ C u*expand K 4 l-t := by
    rw [← GD.xpow_cancel h₀]
    have hd'' := dvd_mul_of_dvd_right ((pow_dvd_pow X (by decide : 13 ≤ 4*4)).trans hj)
      (C (u^4))
    rw [show C (u^3)*expand K 4 f*(C u*expand K 4 l-t) =
        reflect (33+11) R-C (u^4)*(expand K 4 g-expand K 4 f*expand K 4 l) by
      dsimp [t]; simp only [map_pow] at he ⊢; linear_combination he]
    exact dvd_sub hd' hd''
  have hz' := X_pow_dvd_iff.mp hz (3*4) (by decide)
  rw [coeff_sub,coeff_C_mul,coeff_expand_mul (by decide : 0 < 4),
    coeff_eq_zero_of_natDegree_lt (show t.natDegree < 3*4 from
      natDegree_reflect_le.trans_lt (max_lt (by decide) (by omega))),sub_zero] at hz'
  exact ⟨f,g,l,hc,hl,(mul_eq_zero.mp hz').resolve_left hu⟩

theorem value_nonzero [IsAlgClosed K] {P Q : Plane K} {v : K} {N : ℕ}
    (h : Residue.Value P Q 33 N 3 v) (hn : 78 ≤ 4*N)
    (hp : Bound (inward 1 4) P (-33)) (hq : Bound (inward 1 4) Q (-44))
    (he : EndForm 3 4 11 4 (initialCol P 1 4 33) (initialCol Q 1 4 44) u L)
    (hu : u ≠ 0) (hL : L ≠ 0) : v ≠ 0 := by
  rintro rfl
  obtain ⟨R,hr,hz,hd⟩ := h.leading (by decide) (by decide : 0 < 1) (by decide : 0 < 4)
    hp (n := 44) hq (by decide) hn he.da
  have hle : R.natDegree ≤ 31 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    by_cases hj' : j = 32
    · subst j; exact hz.trans (zero_mul _)
    exact (degree_lt_iff_coeff_zero _ _).mp hr _ (by omega)
  obtain ⟨_,_,_,hc,hl,hz'⟩ := high_remainder he hu hL hle hd
  exact hc.cube_nonzero hl (by decide : 3 < 4) (by decide) hz'

end J2.Eleven
