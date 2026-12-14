module

public import J2.Ninefold.Shapes

/-! # Normalizing the linear coefficient to ten over the valuation ring -/

@[expose] public section
noncomputable section
namespace J2.Ninefold
open Polynomial GD Good

open scoped Classical

variable {K : Type*} [Field K] {f g u P Q : Polynomial K} {L : K}
    {i j k n : ℕ}
open IsLocalRing

theorem linear_coeff_eight (r : K) : (eight r).coeff 1 = 10*r := by
  have hh := coeff_derivative (eight r) 0
  rw [coeff_zero_eq_eval_zero] at hh
  norm_num [eight,derivative_mul,derivative_pow,map_ofNat] at hh ⊢
  linear_combination -hh

theorem linear_coeff_five (r : K) : (five r).coeff 1 = 10*r := by
  have hh := coeff_derivative (five r) 0
  rw [coeff_zero_eq_eval_zero] at hh
  norm_num [five,derivative_mul,derivative_pow,map_ofNat] at hh ⊢
  linear_combination -hh

theorem dilate_shapes {r d : K} (h : f = eight r ∨ f = five r) (hd : r*d = 1) :
    Good.dilate d f = eight 1 ∨ Good.dilate d f = five 1 := by
  have h₁ : C r*(C d*X) = X := by rw [← mul_assoc,← map_mul,hd,map_one,one_mul]
  have h₂ : C (2*r)*(C d*X) = C 2*X := by rw [map_mul,mul_assoc,h₁]
  rcases h with rfl|rfl
  · left; simp only [eight,map_mul (Good.dilate d),map_pow,map_add,map_one,
      Good.dilate_C,Good.dilate_X,h₁,h₂,mul_one,one_mul]
  right
  simp only [five,map_mul (Good.dilate d),map_pow,map_add,map_one,Good.dilate_C,
    Good.dilate_X,h₂,mul_one]

theorem dilate_twice (f : Polynomial K) (a b : K) :
    Good.dilate b (Good.dilate a f) = Good.dilate (a*b) f := by
  ext i
  rw [coeff_dilate,coeff_dilate,coeff_dilate,mul_pow,mul_assoc]

theorem Corner.normalized [CharZero K] [IsAlgClosed K] (h : Corner f g L)
    (A : ValuationSubring K) [CharP (ResidueField A) 11] :
    ∃ (d : K) (F G : Polynomial A), d ≠ 0 ∧
      F.map A.subtype = Good.dilate d f ∧ G.map A.subtype = Good.dilate d g ∧
      Model F G ∧ F.coeff 1 = 10 ∧
      (F.map (residue A) = eight 1 ∨ F.map (residue A) = five 1) := by
  obtain ⟨d,F,G,s,m,n,hd,hf,hg,ht,he,_⟩ := h.layout A
  obtain ⟨r,hr,ha⟩ := ht.form
  rw [← he] at ha
  have hc : residue A (F.coeff 1) = 10*r := by
    rw [← coeff_map]
    rcases ha with hu|hu
    · rw [hu,linear_coeff_eight]
    rw [hu,linear_coeff_five]
  have hn : (10:ResidueField A) ≠ 0 := by
    rw [← Nat.cast_ofNat,Ne,CharP.cast_eq_zero_iff _ 11]; decide
  have hu := (residue_ne_zero_iff_isUnit _).mp (hc.trans_ne (mul_ne_zero hn hr))
  obtain ⟨a,hu⟩ : F.coeff 1 ∣ (10:A) := hu.dvd
  have hx : r*residue A a = 1 := by
    apply mul_left_cancel₀ hn
    rw [← mul_assoc,← hc,← map_mul,← hu,map_ofNat,mul_one]
  have haz : a ≠ 0 := fun hz => by simp [hz] at hx
  refine ⟨d*A.subtype a,stretch a F,stretch a G,
    mul_ne_zero hd ((map_ne_zero_iff _ A.subtype_injective).mpr haz),?_,?_,
    (h.model hf hg).stretch a,?_,?_⟩
  · rw [stretch_map,hf,dilate_twice]
  · rw [stretch_map,hg,dilate_twice]
  · rw [stretch_coeff,pow_one,← hu]
  rw [stretch_map]
  exact dilate_shapes ha hx

end J2.Ninefold
