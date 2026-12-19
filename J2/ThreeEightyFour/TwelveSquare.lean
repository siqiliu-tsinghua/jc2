module

public import J2.ThreeEightyFour.IntegralTwelve
public import J2.Twin.Rows
public import J2.Coefficients.Odd
import J2.CommonRow.Source

/-! # Two further cancellations in the square of the row at index 56 -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Twelve
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G : Plane K} {z w a b J v : K} {f L : K[X]} {i j n : ℕ}

omit [IsAlgClosed K] in
private theorem skip (hp : border P = f^2) (hf : f ≠ 0) (hdeg : f.natDegree = 16) (hz : f.rootMultiplicity 0 = 2)
    (hd : x K^i ∣ G) (hj : x K^17 ∣ localJac 32 80 P G)
    (hi : i ≤ j) (hl : j ≤ 17) (he : ∀ k : ℕ, i ≤ k → k < j → ¬ 8 ∣ k) : x K^j ∣ G := by
  refine dvd_raise hd hi ?_
  intro k hk hkj hkg hn
  have hr := localJac_relation hkg hj (by omega)
  rw [hp] at hr
  have ho := hr.orders (by decide) (pow_ne_zero _ hf) hn (by rw [natDegree_pow]; rw [hdeg]; omega) 0
  rw [order_pow hf,hz] at ho
  exact he k hk hkj (by omega)

omit [IsAlgClosed K] in
private theorem match_row (hp : border P = f^2) (hf : f ≠ 0)
    (hd : x K^i ∣ G) (hj : x K^17 ∣ localJac 32 80 P G)
    (hi : i < 17) (hu : x K^17 ∣ localJac 32 (80-i) P U) (hn : border U ≠ 0) :
    ∃ c : K, x K^(i+1) ∣ G-MvPolynomial.C c*(x K^i*U) ∧
      x K^17 ∣ localJac 32 80 P (G-MvPolynomial.C c*(x K^i*U)) := by
  have hr := localJac_relation hd hj hi
  have hr' := localJac_relation (show x K^0 ∣ U by simp) hu (by decide)
  rw [coeffX_zero,Nat.cast_zero,sub_zero] at hr'
  obtain ⟨c,hc⟩ : ∃ c : K, coeffX G i = C c * border U := by
    by_cases h : coeffX G i = 0
    · exact ⟨0,by rw [h,map_zero,zero_mul]⟩
    obtain ⟨c,_,hh⟩ := hr.unique hr' (by decide) (by rw [hp];exact pow_ne_zero _ hf) h hn
    exact ⟨c,hh⟩
  refine ⟨c,dvd_succ_of_coeffX (dvd_sub hd (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)) ?_,?_⟩
  · rw [coeffX_sub,coeffX_scale,coeffX_of_pad,hc,sub_self]
  · have hl := localJac_pad (show 80-i ≤ (80:ℤ) by omega) 32 P U
    rw [sub_sub_cancel,Int.toNat_natCast] at hl
    rw [localJac_sub,localJac_C_mul,hl]
    exact dvd_sub hj (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hu _) _)

omit [IsAlgClosed K] in
theorem square_rows (hp : border P = f^2) (hq : border Q = f^3)
    (hf : f ≠ 0) (hdeg : f.natDegree = 16) (hz : f.rootMultiplicity 0 = 2)
    (hj : x K^73 ∣ localJac 32 48 P Q)
    (ht : x K^17 ∣ localJac 32 40 P H) (hn : border H ≠ 0) :
    ∃ a b : K, x K^16 ∣ H^2 - MvPolynomial.C a*(P*Q) -
      MvPolynomial.C b*(x K^8*(P*H)) := by
  have h₀ : localJac 32 32 P P = 0 := by unfold localJac; ring
  have hq' : x K^17 ∣ localJac 32 80 P (P*Q) := by
    rw [show (80:ℤ) = 32+48 by decide,localJac_mul,h₀,zero_mul,zero_add]
    exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow _ (by decide : 17 ≤ 73)) hj) _
  have ht' : x K^17 ∣ localJac 32 72 P (P*H) := by
    rw [show (72:ℤ) = 32+40 by decide,localJac_mul,h₀,zero_mul,zero_add]
    exact dvd_mul_of_dvd_right ht _
  have hs : x K^17 ∣ localJac 32 80 P (H^2) := by
    rw [show (80:ℤ) = ↑(2:ℕ)*40 by decide,localJac_pow]
    exact dvd_mul_of_dvd_right ht _
  obtain ⟨a,ha,ja⟩ := match_row hp hf (show x K^0 ∣ H^2 by simp) hs (by decide)
    (U := P*Q) (by simpa using hq') (by rw [map_mul,hp,hq]; exact mul_ne_zero (pow_ne_zero _ hf) (pow_ne_zero _ hf))
  rw [pow_zero,one_mul] at ha ja
  have ha' := skip hp hf hdeg hz ha ja (j := 8) (by decide) (by decide) (by intros; omega)
  obtain ⟨b,hb,jb⟩ := match_row hp hf ha' ja (by decide) (U := P*H)
    (by norm_num; exact ht') (by rw [map_mul,hp];exact mul_ne_zero (pow_ne_zero _ hf) hn)
  exact ⟨a,b,skip hp hf hdeg hz hb jb (by decide) (by decide) (by intros; omega)⟩

omit [IsAlgClosed K] in
theorem tighten (h : Exterior 2 3 16 7 16 56 1 P Q f J)
    (hz : f.rootMultiplicity 0 = 2) :
    ∃ F H a b, Expansion 2 3 F ∧ First (F 16 P Q) 56 (border H) ∧
      F 16 P Q = x K^56*H ∧ Law 16 96 73 f 56 (border H) ∧
      x K^16 ∣ H^2 - MvPolynomial.C a*(P*Q) - MvPolynomial.C b*(x K^8*(P*H)) := by
  obtain ⟨F,g,ef,hg,hl⟩ := h.index.witness
  obtain ⟨H,he,rfl⟩ := hg.eq
  have hq : border Q = C 1*f^3 := by rw [h.second,map_one,one_mul]
  have hj : localJac 32 48 P Q = MvPolynomial.C J*x K^73 := h.equation
  have hu := ef.jac (D := 16) (by decide) (by decide) h.monic.ne_zero one_ne_zero hq
    h.jn h.equation
  change First (localJac 32 96 P (F 16 P Q)) 73 _ at hu
  rw [he,show localJac 32 96 P (x K^56*H) =
    x K^56*localJac 32 40 P H from localJac_pad (by decide : (40:ℤ) ≤ 96) 32 P H] at hu
  obtain ⟨W,hw,_⟩ := hu.eq
  have ht : x K^17 ∣ localJac 32 40 P H := by
    refine ⟨W,mul_left_cancel₀ (pow_ne_zero 56 (show x K ≠ 0 from MvPolynomial.X_ne_zero _)) ?_⟩
    rw [hw,← mul_assoc,← pow_add]
  obtain ⟨a,b,hh⟩ := square_rows h.first h.second h.monic.ne_zero h.degree hz
    (by rw [hj]; exact dvd_mul_left _ _) ht hg.ne
  exact ⟨F,H,a,b,ef,hg,he,hl,hh⟩

end J2.ThreeEightyFour.Twelve
