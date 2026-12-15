module

public import J2.EightLight.SquareCert
public import J2.Eightfold.Factored

/-! # The mean quartic and the two-point clock -/

@[expose] public section
noncomputable section
namespace J2.EightLight
open Polynomial Eightfold Eightfold.Mother Check

variable {K : Type*} [Field K] {L G : Polynomial K} {r : K}

theorem product_shape [CharZero K] (hl : L.coeff 0 = 1) (dl : L.natDegree ≤ 4) (r : K) :
    ∃ a b c d e : K, factored 4 L r =
      1+C (2*a)*X^1+C (a^2+2*b)*X^2+C (2*(a*b+c))*X^3+C e*X^4+
        C (2*(a*d+b*c))*X^5+C (c^2+2*b*d)*X^6+C (2*c*d)*X^7+C (d^2)*X^8 := by
  let t := r/2
  let F := L+C t*X^2
  have df : F.natDegree ≤ 4 := natDegree_add_le_of_degree_le dl (by compute_degree; decide)
  have hf : F.coeff 0 = 1 := by simp [F,hl]
  let a := F.coeff 1
  let b := F.coeff 2
  let c := F.coeff 3
  let d := F.coeff 4
  have he : F = 1+C a*X^1+C b*X^2+C c*X^3+C d*X^4 := by
    ext i
    by_cases hi : i ≤ 4
    · interval_cases i <;> simp [coeff_one,a,b,c,d,hf]
    rw [coeff_eq_zero_of_natDegree_lt (by omega : F.natDegree < i)]
    simp [coeff_one,coeff_X,coeff_X_pow,show i ≠ 0 by omega,show 1 ≠ i by omega,
      show i ≠ 2 by omega,show i ≠ 3 by omega,show i ≠ 4 by omega]
  have hx : factored 4 L r = F^2-C (t^2)*X^4 := by
    have ht : C r = 2*C t := by rw [← map_ofNat (C : K →+* K[X]) 2,← map_mul]; congr 1; unfold t; ring
    rw [factored,Nat.sub_self,pow_zero,one_mul,ht,map_pow]
    unfold F
    ring
  refine ⟨a,b,c,d,2*d+2*a*c+b^2-t^2,?_⟩
  rw [hx,he]
  simp only [map_add,map_sub,map_mul,map_pow,map_ofNat]
  ring

theorem no_factor [CharZero K] [IsAlgClosed K] (dl : L.natDegree ≤ 4) (hl : L.coeff 0 = 1)
    (v : Mother.Chart 8 6 (factored 4 L r) G) : False := by
  obtain ⟨a,b,c,d,e,he⟩ := product_shape hl dl r
  have h := read v
  rw [he] at h
  simp only [coeff_add,coeff_C_mul,coeff_X_pow,coeff_one] at h
  norm_num at h
  have hv := Quartic.pack h
  obtain ⟨A,hA,σ,hw,i,hi,hn⟩ := hv.project (by decide : Nat.Prime 37) Quartic.homogeneous
    ⟨2,by decide,by rw [value_prime _ Nat.prime_two]; exact one_ne_zero⟩
  exact hn (Quartic.exclude hw i hi)

end J2.EightLight
