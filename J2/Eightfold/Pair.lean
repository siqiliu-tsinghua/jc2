module

public import J2.Eightfold.Binary

/-! # Normalizing the two endpoint values and removing the distinct roots -/

@[expose] public section
noncomputable section
namespace J2.Eightfold.Mother
open Polynomial TwoRoots

variable {K : Type*} [Field K] {a b : K} {M G H f S : Polynomial K} {m n : ℕ}

/-- Both endpoints in the new chart. The undivided right hand side fixes
the normalization even if the leading terms at infinity drop out. -/
structure Chart (m n : ℕ) (M G : Polynomial K) : Prop where
  light : M.natDegree ≤ m
  aux : G.natDegree ≤ n
  m0 : M.coeff 0 = 1
  g0 : G.coeff 0 = 1
  clock : radialClock M G = 13*(1-X)^(m+n)

theorem normalized (hm : M.natDegree ≤ m) (hg : G.natDegree ≤ n)
    (hd : m+3*n=26) (hc : clockOp ((X-C a)*(X-C b)) M G = 1) :
    M.eval a ≠ 0 ∧ ∃ R, Chart m n (C (M.eval a)⁻¹*binary a b m M) R := by
  have ht := transport_pair hm hg hd hc
  have hs := congrArg (eval (0:K)) ht
  simp only [eval_mul,eval_sub,eval_C,eval_one,eval_X,eval_pow,sub_zero,one_pow,radialClock,
    eval_ofNat,zero_mul] at hs
  rw [← coeff_zero_eq_eval_zero,← coeff_zero_eq_eval_zero,binary.bottom,binary.bottom] at hs
  have ha : M.eval a ≠ 0 := by intro he; simp [he] at hs
  have hb : G.eval a ≠ 0 := by intro he; simp [he] at hs
  refine ⟨ha,C (G.eval a)⁻¹*binary a b n G,?_⟩
  constructor
  · exact (natDegree_C_mul_le ..).trans (binary.degree a b hm)
  · exact (natDegree_C_mul_le ..).trans (binary.degree a b hg)
  · rw [coeff_C_mul,binary.bottom,inv_mul_cancel₀ ha]
  · rw [coeff_C_mul,binary.bottom,inv_mul_cancel₀ hb]
  have hw := congrArg (C : K →+* Polynomial K) hs
  simp only [map_mul,map_sub,map_one,map_ofNat] at hw
  apply mul_left_cancel₀ (mul_ne_zero (C_ne_zero.mpr ha) (C_ne_zero.mpr hb))
  have he : C (M.eval a)*C (G.eval a)*(13*(1-X)^(m+n)) =
      radialClock (binary a b m M) (binary a b n G) := by
    linear_combination -(13*C (M.eval a)*C (G.eval a))*ht +
      radialClock (binary a b m M) (binary a b n G)*hw
  rw [he]
  have hu : C (M.eval a)*C (M.eval a)⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel₀ ha,map_one]
  have hv : C (G.eval a)*C (G.eval a)⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel₀ hb,map_one]
  simp only [radialClock,derivative_mul,derivative_C,zero_mul,zero_add]
  linear_combination (norm := (unfold radialClock; ring)) C (G.eval a)*C (G.eval a)⁻¹*radialClock (binary a b m M) (binary a b n G)*hu +
    radialClock (binary a b m M) (binary a b n G)*hv

variable [CharZero K] [IsAlgClosed K]

theorem reduced_pair (h : Clock 2 3 f S 1) (hh : H ≠ 0) (hq : M ≠ 0)
    (dh : H.natDegree = 2) (dq : M.natDegree = m) (hd : m+3*n=26) (hf : f = H^8*M)
    (ho : ∀ z : K, f.rootMultiplicity z ≤ 8) (hl : ∀ z : K, M.rootMultiplicity z ≤ 1) :
    ∃ G, G.natDegree = n ∧ clockOp H M G = 1 := by
  have hm := mul_ne_zero hh hq
  have hdiv : H*M ∣ S := by
    apply NinetyNine.Eight.dvd_orders hm
    intro z
    have hz := ho z
    have h₀ := hl z
    rw [hf,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hh) hq),order_pow hh] at hz
    rw [rootMultiplicity_mul hm]
    by_cases hp : 0 < H.rootMultiplicity z+M.rootMultiplicity z
    · have hr : f.IsRoot z := by
        rw [← rootMultiplicity_pos h.nz,hf,
          rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hh) hq),order_pow hh]
        omega
      have := (rootMultiplicity_pos h.nonzero).mpr (h.at_root hr).1
      omega
    omega
  obtain ⟨R,hr⟩ := hdiv
  have hn := h.nonzero
  rw [hr] at hn
  have dg : S.natDegree = 2+m+R.natDegree := by
    rw [hr,natDegree_mul hm (right_ne_zero_of_mul hn),natDegree_mul hh hq,dh,dq]
  have df : f.natDegree = 16+m := by
    rw [hf,natDegree_mul (pow_ne_zero _ hh) hq,natDegree_pow,dh,dq]
  have dd := h.degree (by omega) (by omega)
  refine ⟨R,by omega,?_⟩
  have he := h.eqn
  rw [hf,hr,derivative_mul,derivative_pow,derivative_mul,derivative_mul] at he
  norm_num [map_ofNat] at he
  apply mul_left_cancel₀ h.nz
  rw [hf,clockOp]
  linear_combination he

end J2.Eightfold.Mother
