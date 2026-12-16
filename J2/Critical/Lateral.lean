module

public import J2.Critical.Branch
public import J2.FoldPlane.Order

/-! # The lateral derivative measures the eighth row on a translated square -/

@[expose] public section
noncomputable section
namespace J2.Critical
open MvPolynomial IsLocalRing Good FoldPlane

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {P Q H L A B : Plane K} {U V W : Plane (ResidueField O)}
    {a b c d : K} {n k : ℕ}

theorem red_lateral (hp : RedPlane O P U) (n : ℕ) :
    RedPlane O (lateral n P) (lateral n U) := by
  have ht : RedPlane O (n:Plane K) (n:Plane (ResidueField O)) :=
    ⟨n,map_natCast _ _,map_natCast _ _⟩
  have hy : RedPlane O (y K) (y (ResidueField O)) := ⟨y O,map_X _ _,map_X _ _⟩
  exact (ht.mul hp).sub (hy.mul (hp.deriv 1))

theorem lateral_agree (r : ℕ) (h : Agree n P Q) : Agree n (lateral r P) (lateral r Q) := by
  have he : x K^n ∣ pderiv 1 (P-Q) := by
    obtain ⟨E,he⟩ := h
    rw [he,pderiv_mul,pderiv_pow,x,pderiv_X_of_ne (by decide : (0:Fin 2) ≠ 1),
      mul_zero,zero_mul,zero_add]
    exact dvd_mul_right _ _
  rw [Agree,lateral,lateral,sub_sub_sub_comm,← mul_sub,← mul_sub,← map_sub]
  exact dvd_sub (dvd_mul_of_dvd_right h _) (dvd_mul_of_dvd_right he _)

theorem diag_zero (n : ℕ) : lateral n (diag K n) = 0 := by
  unfold lateral diag
  rw [pderiv_mul,pderiv_pow,pderiv_pow,x,y,pderiv_X_self,
    pderiv_X_of_ne (by decide : (0:Fin 2) ≠ 1)]
  cases n with
  | zero => simp
  | succ n => rw [Nat.succ_sub_one,pow_succ]; ring

theorem lateral_linear (n : ℕ) (P Q : Plane K) (c : K) :
    lateral n (P+C c*Q) = lateral n P+C c*lateral n Q := by
  simp only [lateral,map_add,pderiv_C_mul]
  ring

/-- The square and cube have proportional lateral derivatives. The first
    remaining term is the deviation in row eight. -/
theorem remainder (hp : Agree 9 P (H^2+C c*diag K 8))
    (hq : Agree 9 Q (H^3+C b*(diag K 8*H))) (h₂ : (2 : K) ≠ 0) :
    Agree 9 (lateral 12 Q) (lateral 8 P*(C (3/2 : K)*H) +
      x K^8*(C b*y K^8*lateral 4 H)) := by
  have hu : lateral 8 (H^2+C c*diag K 8) = 2*H*lateral 4 H := by
    rw [lateral_linear,diag_zero,mul_zero,add_zero,sq,
      show lateral 8 (H*H) = _ from lateral_mul 4 4 H H]
    ring
  have hv : lateral 12 (H^3+C b*(diag K 8*H)) =
      3*H^2*lateral 4 H+C b*(diag K 8*lateral 4 H) := by
    rw [lateral_linear,pow_succ H 2,
      show lateral 12 (H^2*H) = _ from lateral_mul 8 4 (H^2) H,
      show lateral 12 (diag K 8*H) = _ from lateral_mul 8 4 (diag K 8) H,diag_zero,
      sq,show lateral 8 (H*H) = _ from lateral_mul 4 4 H H]
    ring
  have h := lateral_agree 8 hp
  have g := lateral_agree 12 hq
  rw [hu] at h
  rw [hv] at g
  have h₁ : (2 : Plane K)*C (3/2:K) = 3 := by
    rw [← map_ofNat (C : K →+* Plane K) 2,← map_mul,mul_div_cancel₀ _ h₂,map_ofNat]
  apply g.trans
  apply Agree.trans _ ((h.symm.mul (.refl _)).add (.refl _))
  apply Agree.of_eq
  unfold diag
  linear_combination -H^2*lateral 4 H*h₁

end J2.Critical
