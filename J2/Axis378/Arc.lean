module

public import J2.IntegralThree.Model

/-! # The ramified arc at slope 11/3 and its polar polynomial -/

@[expose] public section
noncomputable section
namespace J2.Axis378
open Residue Poles
open scoped Classical

open IntegralAxis IntegralThree TwoRoots MvPolynomial
variable {K : Type*} [Field K] {f A : Polynomial K} {n : ℕ}

def point (A : Polynomial K) := arc 11 (Polynomial.expand K 3 A)

abbrev Ψ (A : Polynomial K) (w : RatPlane K) :=
  atPair (base K) (((X₀ K)⁻¹)^3*embed K (point A)) w

@[simp] theorem expanded_zero (A : Polynomial K) :
    (Polynomial.expand K 3 A).eval 0 = A.eval 0 := by
  simp [Polynomial.expand_eq_comp_X_pow,Polynomial.eval_comp]

theorem head_of_point (A : Polynomial K) :
    border (point A) = Polynomial.C (A.eval 0) := by
  rw [point,arc_border (by decide),expanded_zero]

/-- After division by the cubed parameter at most four negative powers
of the first coordinate are needed. The last step detects the transverse term. -/
theorem polar [CharZero K] (hn : n ≤ 4) (ha : A.eval 0 ≠ 0) (f : Polynomial K) :
    ∃ (R : Polynomial K) (V : Plane K) (b : K), R.natDegree ≤ n ∧
      (f.eval 0 ≠ 0 → R.natDegree = n) ∧ border V = Polynomial.C b*Polynomial.X ∧
      (n < 4 → b = 0) ∧ (n = 4 → f.eval 0 ≠ 0 → b ≠ 0) ∧
      ∀ w, (X₀ K)⁻¹*embed K V + Ψ A w (along R) =
        ((X₀ K)⁻¹^3)^n * embed K (along (Polynomial.expand K 3 f)) := by
  induction n generalizing f with
  | zero =>
    refine ⟨0,x K*along (Polynomial.expand K 3 f),0,by simp,by simp,by simp,
      fun _ => rfl,by simp,fun w => ?_⟩
    simp [X₀]
  | succ n ih =>
    let c := f.eval 0 / A.eval 0^(n+1)
    have hc : Polynomial.X ∣ f-Polynomial.C c*A^(n+1) := by
      rw [Polynomial.X_dvd_iff,Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_sub,
        Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,
        div_mul_cancel₀ _ (pow_ne_zero _ ha),sub_self]
    obtain ⟨g,hg⟩ := hc
    obtain ⟨R,V,b,hd,_,hb,h₀,_,he⟩ := ih (by omega) g
    rw [h₀ (by omega),map_zero,zero_mul] at hb
    obtain ⟨L,hl,ht⟩ := expand_arc (by decide : 0 < 11) (Polynomial.expand K 3 A) n
    rw [expanded_zero] at ht
    let q := 12-3*(n+1)
    refine ⟨Polynomial.C c*Polynomial.X^(n+1)+R,V-C c*(x K^q*L),
      if q = 0 then -(c*(((n:K)+1)*A.eval 0^n)) else 0,?_,?_,?_,?_,?_,fun w => ?_⟩
    · exact (Polynomial.natDegree_add_le ..).trans (max_le
        ((Polynomial.natDegree_C_mul_le ..).trans (Polynomial.natDegree_X_pow _).le) (by omega))
    · intro hf
      have hc' : c ≠ 0 := div_ne_zero hf (pow_ne_zero _ ha)
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt,
        Polynomial.natDegree_C_mul hc',Polynomial.natDegree_X_pow]
      rw [Polynomial.natDegree_C_mul hc',Polynomial.natDegree_X_pow]
      omega
    · by_cases hq : q = 0
      · simp [hq,hb,ht,mul_assoc]
      · simp [hq,hb]
    · intro h
      rw [ite_eq_right (show q ≠ 0 by unfold q; omega)]
    · intro h hf
      rw [ite_eq_left (show q = 0 by unfold q; omega)]
      exact neg_ne_zero.mpr (mul_ne_zero (div_ne_zero hf (pow_ne_zero _ ha))
        (mul_ne_zero (by exact_mod_cast n.succ_ne_zero) (pow_ne_zero _ ha)))
    have hh : along (Polynomial.expand K 3 f) =
        C c*along (Polynomial.expand K 3 A)^(n+1)+x K^3*along (Polynomial.expand K 3 g) := by
      rw [sub_eq_iff_eq_add.mp hg,map_add,map_mul,Polynomial.expand_X,map_mul,
        Polynomial.expand_C,map_pow,map_add,map_mul,map_pow,along_X,map_mul,along_C,map_pow,add_comm]
    have hz : x K*point A^(n+1) =
        x K*along (Polynomial.expand K 3 A)^(n+1)+(x K^3)^(n+1)*(x K^q*L) := by
      rw [point,hl,mul_add,← pow_mul,← mul_assoc _ (x K^q),← pow_add,
        show 3*(n+1)+q = 12 by unfold q; omega]
      ring
    have hz' := congrArg (embed K) hz
    rw [map_sub,map_add along,map_add (Ψ A w),eq_sub_iff_add_eq'.mpr (he w)]
    rw [hh]
    have hx := sx_ne K
    simp only [map_mul,map_pow,map_add] at hz'
    simp only [Ψ,X₀,map_mul,map_pow,map_add,at_C,at_x,mul_pow,along_C,along_X,
      show ∀ v : K, base K v = embed K (C v) from fun _ => rfl,inv_pow]
    field_simp
    linear_combination embed K (C c)*(embed K (x K)^3)^n*hz'

theorem bend [CharZero K] (ha : A.eval 0 ≠ 0) :
    ∃ (R : Polynomial K) (V : Plane K) (b : K), R.natDegree = 4 ∧ b ≠ 0 ∧
      border V = Polynomial.C b*Polynomial.X ∧
      (X₀ K)⁻¹*embed K V + Ψ A ((X₀ K)⁻¹*embed K V) (along R) = ((X₀ K)⁻¹^3)^4 := by
  obtain ⟨R,V,b,_,hd,hb,_,h₁,h₂⟩ := polar (n := 4) le_rfl ha 1
  refine ⟨R,V,b,hd (by simp),h₁ rfl (by simp),hb,?_⟩
  simpa only [map_one,mul_one] using h₂ ((X₀ K)⁻¹*embed K V)

end J2.Axis378
