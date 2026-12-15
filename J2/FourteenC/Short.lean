module

public import J2.FourteenC.Moving
public import J2.LogBlock.Outer

/-! # Combining the first two terms of the origin factors -/

@[expose] public section
noncomputable section
namespace J2.FourteenC
open Polynomial IsLocalRing Good LogBlock Fourteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
local notation "red" => residue O
local notation "E" => ResidueField O
variable {s : Setup O} {P Q U V A B : O[X]} {a b c d ρ : O} {t : ResidueField O} {i j n m e : ℕ}
variable {u v x y l τ : O} {r : Gauge O 420}

local notation "φ" => proj r.π 85

def Short (r : Gauge O 420) (P : O[X]) (τ : O) :=
  ∃ b d : O, r.π^35 ∣ b ∧ r.π^70 ∣ d ∧ P.map (proj r.π 85) =
    (1+C (proj r.π 85 b)*X+C (proj r.π 85 d)*X^2)*(1+C (proj r.π 85 τ)*X^5)

theorem short_jet (hf : P.coeff 0 = 1) (hh : ∀ i, r.π^(35*i) ∣ P.coeff i) :
    Short r P 0 := by
  refine ⟨P.coeff 1,P.coeff 2,hh 1,hh 2,?_⟩
  rw [map_zero,map_zero,zero_mul,add_zero,mul_one]
  ext i
  rw [coeff_map]
  by_cases hi : i ≤ 2
  · interval_cases i <;> norm_num [hf,coeff_C_mul_X_pow,coeff_C_mul,coeff_X_pow,
      coeff_X,coeff_one]
  have hz := vanish.mpr ((pow_dvd_pow r.π (by omega : 85 ≤ 35*i)).trans (hh i))
  rw [hz,coeff_eq_zero_of_natDegree_lt
    (lt_of_le_of_lt (by compute_degree!) (show 2 < i by omega))]

theorem Short.mul (hp : Short r P 0) (hq : Short r Q τ) :
    Short r (P*Q) τ := by
  obtain ⟨b,d,hb,hd,hP⟩ := hp
  obtain ⟨x,y,hx,hy,hQ⟩ := hq
  have hz {l u : O} (hl : r.π^35 ∣ l) (hu : r.π^70 ∣ u) :
      C (φ l)*C (φ u) = 0 := by
    rw [← map_mul,← map_mul,show φ (l*u) = 0 from vanish.mpr
      ((pow_dvd_pow _ (by decide : 85 ≤ 35+70)).trans (by rw [pow_add];exact mul_dvd_mul hl hu)),
      map_zero]
  have hh : r.π^70 ∣ b*x := by
    rw [show 70 = 35+35 by decide,pow_add]; exact mul_dvd_mul hb hx
  refine ⟨b+x,d+y+b*x,dvd_add hb hx,dvd_add (dvd_add hd hy) hh,?_⟩
  rw [Polynomial.map_mul,hP,hQ,map_zero,map_zero,zero_mul,add_zero,mul_one,
    ← mul_assoc]
  congr 1
  simp only [map_add,map_mul]
  linear_combination X^3*hz hb hy + X^3*hz hx hd +
    X^4*hz ((pow_dvd_pow _ (by decide : 35 ≤ 70)).trans hd) hy

theorem short_reflected (hm : P.Monic) (hd : P.natDegree = n)
    (hh : ∀ i, i ≤ n → r.π^(35*i) ∣ ρ^i*P.coeff (n-i)) :
    Short r (stretch ρ (reflect n P)) 0 := by
  apply short_jet
  · rw [stretch_coeff,coeff_reflect,revAt_zero,← hd,hm.coeff_natDegree,pow_zero,mul_one]
  intro i
  rw [stretch_coeff,coeff_reflect,mul_comm _ (ρ^i)]
  by_cases hi : i ≤ n
  · rw [revAt_le hi]
    exact hh i hi
  rw [revAt_eq_self_of_lt (by omega),coeff_eq_zero_of_natDegree_lt (by omega),mul_zero]
  exact dvd_zero _

theorem short_five (h₀ : P.coeff 0 = 1) (h₁ : r.π^35 ∣ P.coeff 1)
    (h₂ : r.π^70 ∣ P.coeff 2) (h₃ : φ (P.coeff 3) = 0) (h₄ : φ (P.coeff 4) = 0)
    (h₅ : P.natDegree ≤ 5) (h₆ : φ (P.coeff 1*P.coeff 5) = 0)
    (h₇ : φ (P.coeff 2*P.coeff 5) = 0) : Short r P (P.coeff 5) := by
  refine ⟨P.coeff 1,P.coeff 2,h₁,h₂,?_⟩
  rw [show (1+C (φ (P.coeff 1))*X+C (φ (P.coeff 2))*X^2)*(1+C (φ (P.coeff 5))*X^5) =
      1+C (φ (P.coeff 1))*X+C (φ (P.coeff 2))*X^2+C (φ (P.coeff 5))*X^5 by
    have hx := congrArg C h₆
    have hy := congrArg C h₇
    simp only [map_mul,map_zero] at hx hy
    linear_combination X^6*hx+X^7*hy]
  ext i
  rw [coeff_map]
  by_cases hi : i ≤ 5
  · interval_cases i <;> norm_num [h₀,h₃,h₄,coeff_C_mul,coeff_X_pow,coeff_X,coeff_one]
  rw [coeff_eq_zero_of_natDegree_lt (h₅.trans_lt (by omega)),map_zero,
    coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (by compute_degree!) (show 5 < i by omega))]

theorem quintic_part [CharZero K] [CharP (ResidueField O) 5] (hp : P.Monic)
    (hd : P.natDegree = 5) (he : derivative P = C d*U) (hh : 5 ∣ ρ^12*d)
    (hr : red ρ = 0) (r : Gauge O 420) :
    ∃ τ : O, red τ = 0 ∧ Short r (stretch ρ (reflect 5 P)) τ := by
  let F := stretch ρ (reflect 5 P)
  have hc (i : ℕ) (hi : i ≤ 5) : F.coeff i = ρ^i*P.coeff (5-i) := by
    unfold F
    rw [stretch_coeff,coeff_reflect,revAt_le hi,mul_comm]
  have ht (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 4) : d ∣ P.coeff (5-i) :=
    derivative_bound he (by omega)
  have hx (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 2) :
      proj r.π 85 (F.coeff i*F.coeff 5) = 0 := by
    rw [vanish,hc i (by omega),hc 5 le_rfl,mul_mul_mul_comm,← pow_add]
    exact r.outer hh (by decide) (by omega) (by omega)
      (dvd_mul_of_dvd_left (ht i hi (by omega)) _)
  refine ⟨F.coeff 5,?_,short_five ?_ ?_ ?_ ?_ ?_ ?_ (hx 1 le_rfl (by decide))
    (hx 2 (by decide) le_rfl)⟩
  · rw [hc 5 le_rfl,map_mul,map_pow,hr,zero_pow (by decide : 5 ≠ 0),zero_mul]
  · rw [hc 0 (by decide),pow_zero,one_mul,Nat.sub_zero,← hd,hp.coeff_natDegree]
  · rw [hc 1 (by decide)]
    exact r.outer hh (by decide) (by decide) (by decide) (ht _ (by decide) (by decide))
  · rw [hc 2 (by decide)]
    exact r.outer hh (by decide) (by decide) (by decide) (ht _ (by decide) (by decide))
  · rw [vanish,hc 3 (by decide)]
    exact r.outer hh (by decide) (by decide) (by decide) (ht _ (by decide) (by decide))
  · rw [vanish,hc 4 (by decide)]
    exact r.outer hh (by decide) (by decide) (by decide) (ht _ (by decide) (by decide))
  exact (stretch_degree ..).trans (natDegree_reflect_le.trans (max_le le_rfl hd.le))

end J2.FourteenC
