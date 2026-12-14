module

public import J2.TwoForty.Eleven.Normalize

/-! # The three vanished coefficients exclude the elevenfold child -/

@[expose] public section
noncomputable section
namespace J2.TwoForty.AtEleven
open Polynomial

variable {K : Type*} [Field K] {P Q A B : Plane K} {b t κ a d e c u v : K}
    {m n i j k r : ℕ} {f g S T W U : Polynomial K}


theorem op_le (r : ℕ) (hf : f.natDegree ≤ m) : (op r f).natDegree ≤ m := by
  rw [op,← map_ofNat C (n := 3),← map_natCast C]
  exact (natDegree_sub_le ..).trans (max_le ((natDegree_C_mul_le ..).trans
    ((GD.radial_le _).trans hf)) ((natDegree_C_mul_le ..).trans hf))

theorem second_le (r : ℕ) (t : K) (hf : f.natDegree ≤ m) (hs : S.natDegree ≤ m) :
    (second t r f S).natDegree ≤ m := by
  rw [second,← map_ofNat C (n := 2),← map_pow]
  exact (natDegree_sub_le ..).trans (max_le ((natDegree_C_mul_le ..).trans hs)
    ((natDegree_C_mul_le ..).trans (op_le _ (op_le _ hf))))

theorem third_le (r : ℕ) (t : K) (hf : f.natDegree ≤ m) (hs : S.natDegree ≤ m)
    (hw : W.natDegree ≤ m) : (third t r f S W).natDegree ≤ m := by
  rw [third,← map_ofNat C (n := 6),← map_ofNat C (n := 3),← map_mul,← map_pow]
  exact (natDegree_sub_le ..).trans (max_le ((natDegree_sub_le ..).trans (max_le
    ((natDegree_C_mul_le ..).trans hw) ((natDegree_C_mul_le ..).trans
      (op_le _ (second_le _ _ hf hs))))) ((natDegree_C_mul_le ..).trans
        (op_le _ (op_le _ (op_le _ hf)))))

theorem op_low (r : ℕ) (hf : f.coeff 0 = 0) : (op r f).coeff 0 = 0 := by
  rw [op_coeff,hf,mul_zero]

theorem second_low (r : ℕ) (t : K) (hf : f.coeff 0 = 0) (hs : S.coeff 0 = 0) :
    (second t r f S).coeff 0 = 0 := by
  rw [second,← map_ofNat C (n := 2),← map_pow,coeff_sub,coeff_C_mul,coeff_C_mul,
    op_low _ (op_low _ hf),hs,mul_zero,mul_zero,sub_zero]

theorem third_low (r : ℕ) (t : K) (hf : f.coeff 0 = 0) (hs : S.coeff 0 = 0)
    (hw : W.coeff 0 = 0) : (third t r f S W).coeff 0 = 0 := by
  rw [third,← map_ofNat C (n := 6),← map_ofNat C (n := 3),← map_mul,← map_pow,
    coeff_sub,coeff_sub,coeff_C_mul,coeff_C_mul,coeff_C_mul,op_low _ (second_low _ _ hf hs),
    op_low _ (op_low _ (op_low _ hf)),hw,mul_zero,mul_zero,mul_zero,sub_zero,sub_zero]

namespace Input
variable (h : Input P Q A B b t κ)
include h

theorem conditions (hd : d ≠ 0) (hu : U.natDegree ≤ 13)
    (he : 5*AtEleven.second t 3 (border P) (coeffX P 2) = act 3 (border P) U)
    (hr : EqualAt 7 (series 3 (AtEleven.lead d (b⁻¹^3) 9 (border P)) (data d t U u v))
      (physical d (b⁻¹^3) t 9 P)) :
    Conditions (AtEleven.lead d (b⁻¹^3) 9 (border P)) (data d t U u v) := by
  have ht : t⁻¹ = 8*b := (eq_inv_of_mul_eq_one_left h.weight).symm
  have hb := h.bn
  constructor
  · intro i hi _
    have hh := second_le 3 t h.main.da.le (h.left.horizontal_degree 2)
    rw [high_eq hd hu h.main.da.le,← he,← map_ofNat C (n := 5),coeff_C_mul,
      coeff_eq_zero_of_natDegree_lt (hh.trans_lt (by omega))]
    ring
  · have hh := hr.2.2.1 0 (by decide)
    simp only [series,physical,lead_eq _ _ _ (show 0 ≤ 9 by decide),Nat.sub_zero,
      h.top2,pow_zero,mul_one,ht] at hh
    rw [hh,show (data d t U u v).s = 1 from rfl]
    field_simp
    ring
  · have hh := hr.2.2.2 0 (by decide)
    simp only [series,physical,lead_eq _ _ _ (show 0 ≤ 9 by decide),Nat.sub_zero,
      h.top3,pow_zero,mul_one,ht] at hh
    rw [hh,show (data d t U u v).s = 1 from rfl]
    field_simp
    ring

theorem impossible [CharZero K] [IsAlgClosed K] : False := by
  obtain ⟨h₂,h₃⟩ := rows h
  obtain ⟨U,hu,hp,hq⟩ := layer₂ h.main h₂
    (second_low _ _ h.main.za h.low2) (second_low _ _ h.main.zb h.lowQ)
    (second_le _ _ h.main.da.le (h.left.horizontal_degree 2))
  obtain ⟨u,v,c,hw,hz⟩ := layer₃ h.main h₃ (third_low _ _ h.main.zb h.lowQ h.low3)
    (third_le _ _ h.main.da.le (h.left.horizontal_degree 2) (h.left.horizontal_degree 3))
  have ht : t ≠ 0 := fun he => one_ne_zero (α := K) (h.weight.symm.trans (by rw [he,mul_zero]))
  have hc := h.main.corner
  rw [leadingCoeff,h.main.da,h.lead,leadingCoeff,h.main.db,h.leadQ,← inv_pow,← inv_pow] at hc
  apply obstruction hc
  intro d hd
  have ha := series_read hd ht (r := 3) h.main.da hu h.p1 hp hw (by decide) (b⁻¹^3)
  have hb := series_read hd ht (r := 4) h.main.db hu h.q1 hq (c := 0)
    (by rw [map_zero,zero_mul,add_zero,hz]) (by decide) (b⁻¹^4)
  exact ⟨adjustedU d t U,d*t⁻¹^3*u,t⁻¹^3*v,(natDegree_C_mul_le ..).trans
    ((Eleven.dilate_degree ..).trans hu),h.conditions hd hu hp ha,read_zero h d rfl ha hb⟩

end Input

theorem impossible [CharZero K] [IsAlgClosed K] (h : InnerEleven P Q f κ)
    (hp : Bound (axis 0) P 9) (hq : Bound (axis 0) Q 12) : False := by
  obtain ⟨_,_,_,_,_,_,_,t⟩ := input h hp hq
  exact t.impossible

end J2.TwoForty.AtEleven
