module

public import J2.OneEighty.QuintLift

/-! # The forward and reverse lifts disagree at the same corner -/

@[expose] public section
noncomputable section
namespace J2.OneEighty.Quint
open Residue Approx Polynomial

variable {K : Type*} [Field K] {P Q R S : Plane K} {f : Polynomial K} {d J : K} {γ : ℕ}

theorem factor_initial (d : K) : initialCol (factor d) 3 4 3 = X^3 := by
  rw [initialCol,show factor d = MvPolynomial.monomial (idx 0 3) 1 -
    MvPolynomial.monomial (idx 1 2) d by simp [factor,monomial_pair]; ring,
    map_sub,reindex_term,reindex_term]
  norm_num [wt_inward]

theorem lifted_initial (h : Starts S 8) (hb : Bound (inward 3 4) S (-((3:ℤ)*↑(8:ℕ))))
    (hz : entry S 6 0 = 0) : ∃ a b : K, initialCol S 3 4 8 = C a * X^8 + C b * X^4 := by
  have hh : (initialCol S 3 4 8).coeff 0 = 0 := by
    have h₁ := profile_coeff (homogeneous_face (inward 3 4) (-((3:ℤ)*↑(8:ℕ))) S)
      (by decide : (1:Fin 2) ≠ 0) (by decide : inward 3 4 0 ≠ 0)
      (by rw [wt_inward,idx_left,idx_right]; decide :
        wt (inward 3 4) (idx 6 0) = -((3:ℤ)*↑(8:ℕ)))
    rw [idx_right,coeff_face,ite_eq_left (by rw [wt_inward,idx_left,idx_right]; decide)] at h₁
    erw [initialCol,hb.border_reindex,h₁]
    exact hz
  refine ⟨(initialCol S 3 4 8).coeff 8,(initialCol S 3 4 8).coeff 4,?_⟩
  ext j
  rw [coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
  split
  next hj => subst j; simp
  next hj =>
    split
    next hj => simp [hj]
    next hj' =>
      rw [zero_add]
      rcases lt_trichotomy j 8 with ht|ht|ht
      · by_cases he : j = 0
        · rwa [he]
        exact hb.initial_gap (a := 3) (b := 4) (by decide) ht.le (by omega)
      · contradiction
      exact coeff_eq_zero_of_natDegree_lt ((h.column_degree (by decide) (by decide) hb).trans_lt ht)

theorem expansion (a b : K) : (C a*X^8+C b*X^4)^4 =
    C (a^4)*X^32+C (4*a^3*b)*X^28+C (6*a^2*b^2)*X^24+C (4*a*b^3)*X^20+C (b^4)*X^16 := by
  simp only [map_pow,map_mul,map_ofNat]
  ring

namespace Data

variable [CharZero K] [IsAlgClosed K] (h : Data γ P Q R f J)
include h

theorem forward (he : x K^7 ∣ (factor d)^4*P-S^4) (hz : entry S 6 0 = 0) : False := by
  have hp := h.starts d
  have hh := h.weighted d
  obtain ⟨T,hT⟩ := he
  have hs := starts_pow hp hT (by decide) (by decide)
  have hb := hs.power_bound (a := 3) (b := 4) hp (by decide) (by decide) hh ⟨T,hT⟩
    (by decide) (by decide)
  obtain ⟨a,b,hb'⟩ := lifted_initial hs hb hz
  have h₁ : initialCol ((factor d)^4*P) 3 4 32 = X^12 * initialCol P 3 4 20 := by
    rw [show (X^12:Polynomial K) = (X^3)^4 by rw [← pow_mul],← factor_initial d]
    exact (congrArg border (((factor_bound d).pow 4).reindex_mul h.tie.first 1)).trans
      (by rw [(factor_bound d).reindex_pow,map_mul,map_pow]; rfl)
  have h₂ : initialCol (S^4) 3 4 32 = (C a*X^8+C b*X^4)^4 := by
    rw [← hb']
    exact (congrArg border (hb.reindex_pow 1 4)).trans (map_pow _ _ _)
  have read' (i : ℕ) (hi : 96 < 28+3*(i+12)) :
      (initialCol P 3 4 20).coeff i = ((C a*X^8+C b*X^4)^4).coeff (i+12) := by
    have hx := hh.initial_equal (a := 3) (b := 4) (hb.pow 4) ⟨T,hT⟩ hi
    rw [h₁,h₂,coeff_X_pow_mul] at hx
    exact hx
  have t₀ := read' 20 (by decide)
  have t₁ := read' 16 (by decide)
  have t₂ := read' 12 (by decide)
  simp only [expansion,coeff_add,coeff_C_mul_X_pow] at t₀ t₁ t₂
  norm_num at t₀ t₁ t₂
  obtain ⟨u,L,hu,hn,hf⟩ := h.form
  apply Quint.root hf hu hn
  rw [← hf.leadA,t₀,t₁,t₂]
  ring

theorem clash (hl : Level (dir 1 1) P 32) (hw : Rim 16 P d) : False := by
  obtain ⟨S,hb,hs,he⟩ := h.lift hl d
  have hd : (X^3*f).natDegree = 11 := by
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) h.monic.ne_zero,natDegree_X_pow,h.degree]
  have ht : (border S).coeff 11 = 1 := by
    rw [hb,← hd]; exact ((monic_X_pow 3).mul h.monic).coeff_natDegree
  apply h.forward he
  exact Approx.corner (n := 4) (e := 4) (by decide) hw hl h.table.monic hs ht he

end Data
end J2.OneEighty.Quint
