module

public import J2.IntegralAxis.Cube

/-! # Leading terms of the third response in centered coordinates -/

@[expose] public section
noncomputable section
namespace J2.IntegralAxis
open Polynomial GD

variable {K : Type*} [Field K] {P Q : Plane K} {p k n : ℕ} {J j h v w s u a b c d r t : K}
    {R A B F G H I M N U V W T : Polynomial K}
variable {m i l q : ℕ} {f g z e φ ψ : Polynomial K}
local notation "D" => GD.radial

def corrected (k : ℕ) (a b c : K) (A : Polynomial K) :=
  C a*X*flow k 3 1 0 A+flow k 3 b c A

theorem leading_formula (k : ℕ) (v w a b c : K) (A : Polynomial K) :
    3*A*linearTerm v w-br 3 4 A (squareTerm a b c) =
    linearTerm (3*v+(12*k-6)*a) (3*w+(12*k-3)*b)*A+4*corrected k a b c A := by
  simp only [br,squareTerm,linearTerm,corrected,flow,map_add,map_sub,map_mul,map_zero,
    map_natCast,map_one,map_ofNat,Nat.cast_ofNat,derivative_C,derivative_mul,
    derivative_pow,derivative_X]
  ring

theorem corrected_low (hk : 0 < k) (ha : A.natDegree = 3*k)
    (hz : A.coeff (3*k-1) = 0) (a b c : K) : (corrected k a b c A).natDegree < 3*k := by
  have hl := flow_drop 1 0 ha.le (by omega)
  have hd : (flow k 3 1 0 A).natDegree < 3*k-1 := by
    apply GD.degree_drop (by omega) _ (by omega)
    rw [coeff_flow,hz]; ring
  rw [corrected,mul_assoc]
  apply (natDegree_add_le ..).trans_lt
  apply max_lt _ (flow_drop b c ha.le (by omega))
  exact (natDegree_C_mul_le ..).trans_lt (natDegree_mul_le.trans_lt
    (by rw [natDegree_X]; omega))

theorem zero_linear (ha : A ≠ 0) (he : (linearTerm v w*A).natDegree < A.natDegree) :
    v = 0 ∧ w = 0 := by
  have hz : linearTerm v w = 0 := by
    by_contra hn
    rw [natDegree_mul hn ha] at he
    omega
  have h₀ := congrArg (fun f : Polynomial K => f.coeff 0) hz
  have h₁ := congrArg (fun f : Polynomial K => f.coeff 1) hz
  simp [linearTerm] at h₀ h₁
  exact ⟨h₁,h₀⟩

variable [CharZero K]

theorem Layout.leading (h : Layout k s u j v w a b c d A B H M)
    (hz : A.coeff (3*k-1) = 0) :
    (a ≠ 0 ∨ s ≠ 0 ∨ u ≠ 0) ∧
    4*triple k 1 s u (flow k 3 s u A) H M = 4*corrected k a b c A-C d := by
  have hk := h.hk
  have ha := h.degA
  have hr := h.response
  rw [leading_formula k] at hr
  have hl := triple_low (k := k) (i := 1) s u (flow_drop s u ha.le (by omega)) h.degH h.degM
  have hn : A ≠ 0 := ne_zero_of_natDegree_gt (show 0 < A.natDegree by omega)
  have h₄ (f : Polynomial K) (hf : f.natDegree < 3*k) : (4*f).natDegree < 3*k := by
    rw [← map_ofNat C]
    exact (natDegree_C_mul_le ..).trans_lt hf
  have he : (linearTerm (3*v+(12*k-6)*a) (3*w+(12*k-3)*b)*A).natDegree < A.natDegree := by
    rw [ha,show linearTerm (3*v+(12*k-6)*a) (3*w+(12*k-3)*b)*A =
        4*triple k 1 s u (flow k 3 s u A) H M+C d-4*corrected k a b c A by rw [hr]; ring]
    exact (natDegree_sub_le ..).trans_lt (max_lt ((natDegree_add_le ..).trans_lt
      (max_lt (h₄ _ hl) (by rw [natDegree_C]; omega))) (h₄ _ (corrected_low hk ha hz a b c)))
  obtain ⟨h₁,h₂⟩ := zero_linear hn he
  refine ⟨h.nonzero.imp_left (fun hv ha' => ?_),?_⟩
  · rw [ha',mul_zero,add_zero] at h₁
    exact (mul_ne_zero (by norm_num) hv) h₁
  rw [h₁,h₂,linearTerm,map_zero C,zero_mul,add_zero,zero_mul,zero_add] at hr
  exact hr

end J2.IntegralAxis
