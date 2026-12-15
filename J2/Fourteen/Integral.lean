module

public import J2.Fourteen.Linear
public import J2.Fourteen.Setup

/-! # Integral parameters from the last two linear equations -/

@[expose] public section
noncomputable section
namespace J2.Fourteen
open Polynomial IsLocalRing

variable {K : Type*} [Field K] {O : ValuationSubring K}
local notation "red" => residue O
local notation "E" => ResidueField O
variable {w : O[X]} {a b c d ρ : O} {t : ResidueField O} {i j n : ℕ}

theorem solve_over {X U : K} (hc : c ≠ 0) (hd : c*a ∣ b)
    (he : O.subtype c*X+O.subtype b*U = 0) :
    ∃ z : O, X = O.subtype (a*z)*U := by
  obtain ⟨t,ht⟩ := hd
  refine ⟨-t,?_⟩
  apply mul_left_cancel₀ (show O.subtype c ≠ 0 from
    fun h => hc (O.subtype_injective (h.trans (map_zero _).symm)))
  rw [ht,map_mul,map_mul] at he
  rw [map_mul,map_neg]
  linear_combination he

variable [CharP (ResidueField O) 5]

theorem number_unit (O : ValuationSubring K) [CharP (ResidueField O) 5]
    (hn : ¬ 5 ∣ n) : IsUnit (n:O) := by
  rw [← residue_ne_zero_iff_isUnit,map_natCast,Ne,CharP.cast_eq_zero_iff _ 5]
  exact hn

theorem Test.integral (ht : Test (w.map O.subtype)) (hn : w.coeff 4 ≠ 0)
    (hx : w.coeff 4*a ∣ response w 4) (ha : w.coeff 4 ∣ a) (hb : w.coeff 4 ∣ b₂ w) :
    ∃ z y : O, elim w (a*z) y 1 = 0 ∧ 6384*w.coeff 4*y+a₂ w*(a*z)+b₂ w = 0 := by
  obtain ⟨x,h,N,u,hu,he⟩ := ht
  have hc : IsUnit (343:O) := by simpa using number_unit O (n:=343) (by decide)
  have hd : IsUnit (6384:O) := by simpa using number_unit O (n:=6384) (by decide)
  have hm := he.minus
  rw [coeff_map,response_map] at hm
  have hh : (343*w.coeff 4)*a ∣ 19*response w 4 := by
    rw [mul_assoc]
    exact mul_dvd_mul hc.dvd hx
  obtain ⟨z,ez⟩ := solve_over (mul_ne_zero hc.ne_zero hn) hh (X:=x) (U:=u) (by
    simpa only [map_mul,map_ofNat] using hm)
  have h₂ : 6384*w.coeff 4 ∣ a₂ w*(a*z)+b₂ w := by
    apply (mul_dvd_mul hd.dvd (dvd_refl (w.coeff 4)) : 6384*w.coeff 4 ∣ 1*w.coeff 4).trans
    rw [one_mul]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left ha z) _) hb
  have hl := he.last
  rw [coeff_map,a₂_map,b₂_map,ez,map_mul] at hl
  obtain ⟨y,ey⟩ := solve_over (mul_ne_zero hd.ne_zero hn) (a:=1) (b:=a₂ w*(a*z)+b₂ w)
    (by rw [mul_one];exact h₂) (X:=h) (U:=u) (by
      simp only [map_add,map_mul,map_ofNat]
      linear_combination hl)
  rw [one_mul] at ey
  refine ⟨z,y,?_,?_⟩
  · have eq := he.elim
    rw [ez,ey] at eq
    apply O.subtype_injective
    rw [← elim_map,map_one,map_zero]
    apply mul_right_cancel₀ hu
    unfold elim at eq ⊢
    linear_combination eq
  · rw [ey] at hl
    apply O.subtype_injective
    simp only [map_add,map_mul,map_ofNat,map_zero]
    apply mul_right_cancel₀ hu
    linear_combination hl

end J2.Fourteen
