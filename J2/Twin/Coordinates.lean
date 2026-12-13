module

public import J2.Poles.Adjacent
public import J2.Poles.Leading
public import J2.OneFortySeven.Scale

/-! # Normalization at two integral edges -/

@[expose] public section
noncomputable section
namespace J2
open MvPolynomial Poles

variable {K : Type*} [Field K] {P : Plane K} {a b n j r : ℕ} {u : ℤ} {t z : K}

theorem Bound.integral_gap {d : ℕ} (hu : Bound (mixed (u+d) 1) P (a:ℤ))
    (hv : Bound (mixed u 1) P (b:ℤ)) (he : a = b+d*n) :
    Bound (inward d 1) (reindex (mixed (u+d) 1) a 1 P) (-((d:ℤ)*n)) ∧
    reindex (inward d 1) (-((d:ℤ)*n)) 1 (reindex (mixed (u+d) 1) a 1 P) =
      reindex (mixed u 1) b 1 P := by
  have hw (m : Exponent) (hm : m ∈ P.support) :
      -((d:ℤ)*n)-wt (inward d 1) (idx (a-wt (mixed (u+d) 1) m).toNat (m 1)) =
        b-wt (mixed u 1) m := by
    rw [wt_inward,idx_left,idx_right,Int.toNat_of_nonneg (sub_nonneg.mpr (hu m hm)),
      wt_mixed,wt_mixed,he]
    push_cast
    ring
  constructor
  · intro d hd
    obtain ⟨m,hm,rfl⟩ := reindex_hit hd
    exact sub_nonneg.mp ((hw m hm).symm ▸ sub_nonneg.mpr (hv m hm))
  · rw [P.as_sum,map_sum,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro m hm
    rw [reindex_monomial,reindex_monomial,reindex_monomial,idx_right,hw m hm]

theorem Bound.consecutive (hu : Bound (mixed (u+1) 1) P (a:ℤ))
    (hv : Bound (mixed u 1) P (b:ℤ)) (he : a = b+n) :
    Bound (inward 1 1) (reindex (mixed (u+1) 1) a 1 P) (-(n:ℤ)) ∧
    inner n (reindex (mixed (u+1) 1) a 1 P) = reindex (mixed u 1) b 1 P := by
  simpa [inner] using Bound.integral_gap (u := u) (d := 1)
    (by simpa using hu : Bound (mixed (u+↑(1:ℕ)) 1) P (a:ℤ)) hv (by simpa using he : a = b+1*n)

namespace Poles

theorem inner_coeff (h : Bound (inward 1 1) P (-(n:ℤ))) (hj : j ≤ n) :
    (border (inner n P)).coeff j = entry P (n-j) j := by
  rw [border_coeff,← entry,inner]
  exact h.dir_entry (by decide) (by omega)

theorem inner_zero (P : Plane K) (hj : n < j) : (border (inner n P)).coeff j = 0 := by
  rw [border_coeff]
  by_contra hh
  obtain ⟨m,_,hm⟩ := reindex_hit (mem_support_iff.mpr hh)
  have h₀ := congrArg (fun p : Exponent => p 0) hm
  have h₁ := congrArg (fun p : Exponent => p 1) hm
  simp only [idx_left,idx_right,wt_inward] at h₀ h₁
  omega

theorem inner_dilate (h : Bound (inward 1 1) P (-(n:ℤ))) (t a : K) :
    border (inner n (dilate t t a P)) = Polynomial.C (a*t^n)*border (inner n P) := by
  ext j
  rw [Polynomial.coeff_C_mul]
  rcases le_or_gt j n with hj|hj
  · rw [inner_coeff (h.dilate _ _ _) hj,inner_coeff h hj,entry_dilate,← pow_add,Nat.sub_add_cancel hj]
  rw [inner_zero _ hj,inner_zero _ hj,mul_zero]

end Poles

namespace Twin
open Polynomial

def base (K : Type*) [Field K] : Polynomial K := Polynomial.X^5*(Polynomial.X+1)^5

theorem base_monic : (base K).Monic :=
  (monic_X_pow 5).mul (by simpa using (monic_X_add_C (1:K)).pow 5)

theorem base_degree : (base K).natDegree = 10 := by
  have ht : ((Polynomial.X:Polynomial K)+1).Monic := by simpa using monic_X_add_C (1:K)
  rw [base,natDegree_mul (monic_X_pow _).ne_zero (ht.pow _).ne_zero,natDegree_pow,
    natDegree_pow,natDegree_X,← map_one (Polynomial.C : K →+* Polynomial K),
    natDegree_X_add_C]

theorem base_coefficient (r : ℕ) : ((base K)^r).coeff (r*5) = 1 := by
  rw [base,mul_pow,← pow_mul,mul_comm 5]
  have hh := coeff_X_pow_mul ((((Polynomial.X:Polynomial K)+1)^5)^r) (r*5) 0
  rw [zero_add] at hh
  rw [hh,coeff_zero_eq_eval_zero]
  simp

theorem base_order : (base K).rootMultiplicity 0 = 5 := by
  rw [base,rootMultiplicity_mul base_monic.ne_zero,row_order_zero,natTrailingDegree_X_pow,
    rootMultiplicity_eq_zero (by simp [IsRoot] : ¬ (((Polynomial.X:Polynomial K)+1)^5).IsRoot 0),add_zero]

theorem scale {p q a : K} {f : Polynomial K}
    (h : Bound (inward 1 1) P (-↑(r*5:ℕ))) (ht : t ≠ 0)
    (hp : p ≠ 0) (ha : a ≠ 0) (hf : f.Monic) (hd : f.natDegree = 5)
    (hP : border P = Polynomial.C p*(Polynomial.C a*(Polynomial.X^5*(Polynomial.X+Polynomial.C t)^5))^r)
    (hQ : border (inner (r*5) P) = Polynomial.C q*f^r) :
    ∃ c : K, c ≠ 0 ∧ border (dilate t t c P) = base K^r ∧
      border (inner (r*5) (dilate t t c P)) = f^r := by
  let c := (p*(a*t^10)^r)⁻¹
  have hn := mul_ne_zero hp (pow_ne_zero r (mul_ne_zero ha (pow_ne_zero 10 ht)))
  have he : border (dilate t t c P) = base K^r := by
    have hh : Polynomial.C t*Polynomial.X + Polynomial.C t =
        Polynomial.C t*(Polynomial.X+1) := by ring
    rw [border_dilate,hP,mul_comp,C_comp,pow_comp,mul_comp,C_comp,mul_comp,pow_comp,
      X_comp,pow_comp,add_comp,X_comp,C_comp,hh,mul_pow (Polynomial.C t),mul_pow (Polynomial.C t),mul_mul_mul_comm,
      ← pow_add,← map_pow,← mul_assoc (Polynomial.C a),← map_mul,mul_pow,← map_pow,
      ← mul_assoc (Polynomial.C p),← map_mul,← mul_assoc,← map_mul,inv_mul_cancel₀ hn,map_one,one_mul]
    rfl
  refine ⟨c,inv_ne_zero hn,he,?_⟩
  have htop : (border (inner (r*5) (dilate t t c P))).coeff (r*5) = 1 := by
    rw [inner_coeff (h.dilate _ _ _) le_rfl,Nat.sub_self,entry,← border_coeff,he,base_coefficient]
  rw [inner_dilate h,hQ,← mul_assoc,← map_mul] at htop ⊢
  have hfd : (f^r).natDegree = r*5 := by rw [natDegree_pow,hd]
  rw [Polynomial.coeff_C_mul,← hfd,(hf.pow _).coeff_natDegree,mul_one] at htop
  rw [hfd] at htop
  rw [htop,map_one,one_mul]

end Twin

end J2
