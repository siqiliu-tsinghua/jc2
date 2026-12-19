module

public import J2.ThreeEightyFour.AtlasNorm
import J2.Residue.Lead

/-! # Splitting off the degree-seven and degree-six remainders -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open scoped Polynomial
open MvPolynomial Residue Cluster Poles

variable {K : Type*} [Field K] {P Q H U V R G W : Plane K} {f L : K[X]} {a b c J z w v : K} {i j k m n r s : ℕ} {S T N D : Plane K} {d t e l : K} {u A B : ℤ} {g : K[X]}

theorem strip_factor {ω : Weight} (hp : Top ω P A) (h : Bound ω (P*Q) B)
    (he : B ≤ A+u) : Bound ω Q u := by
  by_cases hn : Q = 0
  · rw [hn]; exact bound_zero _ _
  obtain ⟨l,hl⟩ := top_exists ω hn
  have := (hp.mul hl).le h
  exact hl.bound.mono (by omega)

theorem strip_x {ω : Weight} (h : Bound ω (x K^m*Q) B)
    (he : B ≤ (m:ℤ)*ω 0+u) : Bound ω Q u :=
  strip_factor ((top_of_homogeneous (isWeightedHomogeneous_X _ ω 0)
    (X_ne_zero _)).pow m) h he

theorem bound_power {ω : Weight} (h : Bound ω (P^m) A)
    (hm : 0 < m) (he : A < m*(B+1)) : Bound ω P B := by
  by_cases hn : P = 0
  · rw [hn]; exact bound_zero _ _
  obtain ⟨l,hl⟩ := top_exists ω hn
  apply hl.bound.mono
  exact Int.lt_add_one_iff.mp (lt_of_mul_lt_mul_left
    (((hl.pow m).le h).trans_lt he) (by positivity))

theorem scaled_dvd (h : x K^m ∣ P) (ht : t ≠ 0) :
    ∃ U, P = C t*(x K^m*U) := by
  obtain ⟨V,rfl⟩ := h
  refine ⟨C t⁻¹*V,?_⟩
  rw [mul_left_comm (x K^m),← mul_assoc,← map_mul,mul_inv_cancel₀ ht,map_one,one_mul]

theorem NormRows.divides (h : NormRows N z v d) : x K^28 ∣ N := by
  apply x_pow_dvd
  intro m hm
  have he := h.bound m hm
  rw [wt_inward] at he
  omega

def baseThree (S U : Plane K) := S^3+3*(x K^9*(S*U))

variable [CharZero K]

theorem cut_one (h : x K^9 ∣ P-S^2) : ∃ U, P = S^2+2*(x K^9*U) := by
  obtain ⟨U,hu⟩ := scaled_dvd h (by norm_num : (2:K) ≠ 0)
  rw [map_ofNat] at hu
  exact ⟨U,by linear_combination hu⟩

theorem cut_two (hp : P = S^2+2*(x K^9*U)) (hs : border S ≠ 0)
    (hq : border Q = border S^3) (hn : x K^28 ∣ Q^2-P^3) :
    ∃ V, 2*Q = 2*baseThree S U+3*(x K^18*V) := by
  have ht : border (Q+baseThree S U) ≠ 0 := by
    rw [map_add,hq,baseThree,map_add,map_mul,map_mul,map_pow,map_pow,border_x]
    simpa only [zero_pow (by decide : 9 ≠ 0),zero_mul,mul_zero,add_zero,← two_mul] using
      (show (2:K[X])*border S^3 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ hs))
  have hu : x K^18 ∣ (Q+baseThree S U)*(Q-baseThree S U) := by
    rw [show (Q+baseThree S U)*(Q-baseThree S U) =
      (Q^2-P^3)+x K^18*(3*S^2*U^2+8*x K^9*U^3) by rw [hp,baseThree]; ring]
    exact dvd_add ((pow_dvd_pow _ (by decide : 18 ≤ 28)).trans hn) (dvd_mul_right _ _)
  obtain ⟨V,hv⟩ := scaled_dvd (dvd_mul_of_dvd_right (x_pow_cancel ht hu) (2:Plane K))
    (by norm_num : (3:K) ≠ 0)
  rw [map_ofNat] at hv
  exact ⟨V,by linear_combination hv⟩

theorem cut_three (hp : P = S^2+2*(x K^9*U))
    (hq : 2*Q = 2*baseThree S U+3*(x K^18*V))
    (hs : border S ≠ 0) (hn : x K^28 ∣ Q^2-P^3) :
    ∃ D, U^2-S*V = x K^9*D := by
  have hx : x K^27 ∣ x K^18*((12*S^2)*(U^2-S*V)) := by
    rw [show x K^18*((12*S^2)*(U^2-S*V)) = (-4)*(Q^2-P^3)+
        x K^27*(36*S*U*V-32*U^3+9*x K^9*V^2) by
      rw [hp]
      rw [baseThree] at hq
      linear_combination (2*Q+(2*(S^3+3*(x K^9*(S*U)))+3*(x K^18*V)))*hq]
    exact dvd_add (dvd_mul_of_dvd_right ((pow_dvd_pow _ (by decide : 27 ≤ 28)).trans hn) _)
      (dvd_mul_right _ _)
  rw [show (27:ℕ) = 18+9 by decide,pow_add] at hx
  exact x_pow_cancel (by rw [map_mul,map_ofNat,map_pow]
                         exact mul_ne_zero (by norm_num) (pow_ne_zero _ hs))
    ((mul_dvd_mul_iff_left (pow_ne_zero _ (X_ne_zero 0 : x K ≠ 0))).mp hx)

end J2.ThreeEightyFour.Atlas
