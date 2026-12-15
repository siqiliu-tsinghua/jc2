module

public import J2.SixOrigin.Split

/-! # The fourth coefficient vanishes at a quarter of the remaining order -/

@[expose] public section
noncomputable section
namespace J2.SixOrigin
open Polynomial IsLocalRing Good LogBlock Fourteen SixMark

open GD

section
variable {R : Type*} [CommRing R] [CharP R 5] {f g : R[X]} {u : R}

theorem four_power (a : R) : Agree 5 (((1+C a*X)^4)^4) (1+C a*X) := by
  have hh := ((small_power (f:=1+C a*X) (by simp)).pow 3).mul (.refl (1+C a*X))
  rw [one_pow,one_mul,← pow_mul,← pow_succ,show 5*3+1=4*4 by decide,pow_mul] at hh
  exact hh

theorem three_power (a : R) (hu : u^2 = 0) :
    Agree 5 (((1+C a*X)^3+C u*X^2*(1+C a*X))^4)
      ((1+C a*X)^2+4*C u*X^2) := by
  let L := 1+C a*X
  let Y := C u*X^2
  have hy : Y^2 = 0 := by unfold Y;rw [mul_pow,← map_pow,hu,map_zero,zero_mul]
  have he : (L^3+Y*L)^4 = (L^5)^2*(L^2+4*Y) := by
    linear_combination (6*L^8+4*L^6*Y+L^4*Y^2)*hy
  have hh := ((small_power (f:=L) (by simp [L])).pow 2).mul (.refl (L^2+4*Y))
  rw [one_pow,one_mul,← he] at hh
  rw [mul_assoc (4:R[X])]
  exact hh

omit [CharP R 5] in
theorem missing {m n : ℕ} (hf : ∀ i : ℕ, m ≤ i → f.coeff i = 0)
    (hg : g.natDegree ≤ n) (he : m+n ≤ 4) : (f*g).coeff 4 = 0 := by
  rw [coeff_mul]
  refine Finset.sum_eq_zero ?_
  rintro ⟨i,j⟩ hij
  have ht : i+j=4 := Finset.mem_antidiagonal.mp hij
  change f.coeff i*g.coeff j = 0
  by_cases hi : m ≤ i
  · rw [hf i hi,zero_mul]
  rw [coeff_eq_zero_of_natDegree_lt (show g.natDegree < j by omega),mul_zero]
end

variable {K : Type*} [Field K] {O : ValuationSubring K}
local notation "red" => residue O
local notation "E" => ResidueField O
variable {s : Setup O} {P Q U V A B : O[X]} {a b c d ρ : O} {t : ResidueField O} {i j n m e : ℕ}

variable {u v k x y z l τ : O} {σ : ℕ → ResidueField O} {D : ℕ}
variable {W : Zoom 1 P s.G (5*s.u) U}

theorem drop (hm : LogBlock.Level (ρ^4) d) (hr : red ρ = 0) (hn : d ≠ 0)
    (he : LogBlock.Level d (x^5)) (hx : ρ ∣ x) : False := by
  have hh : ρ^4*ρ ∣ ρ^4*1 := by
    rw [← pow_succ,mul_one]
    exact (pow_dvd_pow_of_dvd hx _).trans (hm.trans he).rev
  have hz := cut_unit hr ((mul_dvd_mul_iff_left (hm.symm.nz hn)).mp hh)
  simp at hz

theorem disappear (he : P = A*B) (ha : A.natDegree = i) (hb : B.natDegree = j)
    (hi : i+j = 6) (hl : ∀ l : ℕ, a^l ∣ (reflect i A ^ 4).coeff l)
    (hρ : ρ ∣ a^m) {L : (LogBlock.Cut ρ 1)[X]}
    (hg : Agree 5 (((reflect j B).map (proj ρ 1))^4) L)
    (hd : L.natDegree ≤ n) (hm : m+n ≤ 4) : ρ ∣ term P 4 := by
  rw [← pow_one ρ,← vanish,term,← coeff_map,he,← hi,reflect_mul _ _ ha.le hb.le,
    Polynomial.map_pow,Polynomial.map_mul,mul_pow,← Polynomial.map_pow]
  rw [((Agree.refl _).mul hg).coeff (by decide : 4 < 5)]
  refine missing ?_ hd hm
  intro l h
  rw [coeff_map,vanish,pow_one]
  exact hρ.trans ((pow_dvd_pow _ h).trans (hl l))

end J2.SixOrigin
