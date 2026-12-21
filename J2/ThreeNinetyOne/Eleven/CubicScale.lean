module

public import J2.ThreeNinetyOne.Eleven.CubicInitial

/-! # The weighted scale at the triple point -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good
local notation "L" => Good.linear

open IsLocalRing DoubleMinus
namespace DoublePlus

variable {K : Type*} [Field K] {O : ValuationSubring K}
  {f g h r s w : K[X]} {b c d e p q t : K} {n i j k m : ℕ}
  {F G H R S W : Polynomial (ResidueField O)} {a y z E P Q : ResidueField O}


variable [CharP (ResidueField O) 7]

theorem basis [CharZero K] [IsAlgClosed K] (hp : Red O p 0) (hq : Red O q 0) :
    ∃ t E P Q, Basis O t p q E P Q := by
  let u : Fin 3 → O := ![7,⟨p,hp.mem⟩,⟨q,hq.mem⟩]
  let w : Fin 3 → ℕ := ![21,2,3]
  have hz : ∀ i, residue O (u i) = 0 := by
    intro i
    fin_cases i
    · change residue O 7 = 0
      rw [map_ofNat,show (7:ResidueField O) = 0 by exact_mod_cast CharP.cast_eq_zero _ 7]
    · exact hp.read _
    · exact hq.read _
  obtain ⟨s,v,hs,hs',hv,i,hi⟩ := initial u w (by decide) hz
    ⟨0,show (7:O) ≠ 0 by norm_num⟩
  let t := O.subtype s
  have ht : t ≠ 0 := fun e => hs (O.subtype_injective (by rwa [map_zero]))
  have hm (j : Fin 3) : Red O (t⁻¹^(w j)*O.subtype (u j)) (residue O (v j)) := by
    refine ⟨v j,?_,rfl⟩
    rw [hv j,map_mul,map_pow,inv_pow,show O.subtype s = t from rfl,
      ← mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ ht),one_mul]
    rfl
  refine ⟨t,residue O (v 0),residue O (v 1),residue O (v 2),ht,⟨s,rfl,hs'⟩,?_,hm 1,hm 2,?_⟩
  · have h := hm 0
    change Red O (t⁻¹^21*O.subtype 7) (residue O (v 0)) at h
    rwa [map_ofNat] at h
  fin_cases i
  · exact Or.inl (by rw [show v 0 = 1 from hi,map_one]; exact one_ne_zero)
  · exact Or.inr (Or.inl (by rw [show v 1 = 1 from hi,map_one]; exact one_ne_zero))
  exact Or.inr (Or.inr (by rw [show v 2 = 1 from hi,map_one]; exact one_ne_zero))

theorem first_equations {R : Type*} [Field R] [CharP R 7] {e x y : R}
    (ha : e ≠ 0 ∨ x ≠ 0 ∨ y ≠ 0)
    (hx : 3*e*x+4*x*y^7+x^7*y^3+2*x^10*y = 0)
    (hy : 3*e*y+4*y^8+3*x^9*y^2+5*x^12 = 0) :
    e ≠ 0 ∧ ((x = 0 ∧ y = 0) ∨ (y ≠ 0 ∧ (x = 0 ∨ y^2 = 4*x^3))) := by
  have hz : (7:R) = 0 := by exact_mod_cast CharP.cast_eq_zero R 7
  have h : x^7*(y^2-4*x^3)^2 = 0 := by
    linear_combination y*hx - x*hy + (3*x^13-x^10*y^2)*hz
  have hd : x = 0 ∨ y^2 = 4*x^3 :=
    (mul_eq_zero.mp h).imp (fun u => eq_zero_of_pow_eq_zero u)
      (fun u => sub_eq_zero.mp (eq_zero_of_pow_eq_zero u))
  have hc (n : ℕ) (h : ¬7 ∣ n) : (n:R) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff _ 7]
    exact h
  have hu : y = 0 → x = 0 := by
    intro h
    rw [h] at hy
    simpa [show (5:R) ≠ 0 by exact_mod_cast hc 5 (by decide)] using hy
  refine ⟨?_,by by_cases h : y = 0; exact .inl ⟨hu h,h⟩; exact .inr ⟨h,hd⟩⟩
  intro he
  have hne : y ≠ 0 := by
    intro h
    exact ha.elim (· he) fun u => u.elim (· (hu h)) (· h)
  rcases hd with h|h
  · rw [h,he] at hy
    simp [hne,show (4:R) ≠ 0 by exact_mod_cast hc 4 (by decide)] at hy
  have hh : (5:R)*x^12 = 0 := by
    rw [he,show y^8 = (y^2)^4 by ring,h] at hy
    linear_combination hy - 148*x^12*hz
  have hh' := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hh).resolve_left
    (show (5:R) ≠ 0 by exact_mod_cast hc 5 (by decide)))
  rw [hh',zero_pow (by decide : 3 ≠ 0),mul_zero] at h
  exact hne (eq_zero_of_pow_eq_zero h)

end DoublePlus

end J2.ThreeNinetyOne.Eleven
