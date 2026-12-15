module

public import J2.LightEight.Raw

/-! # Normalize all moments by the difference of endpoint values -/

@[expose] public section
noncomputable section
namespace J2.LightEight
open Polynomial Poles Residue DoubleSeven

variable {K : Type*} [Field K] {P Q R W U : Plane K} {F G H E Z f : K[X]}
    {a b c d u v w e τ β α J t : K} {j k i r l : ℕ}
open TwoTwentyEight hiding Twin

def probeJet (w b t : K) (E : K[X]) (j l k i : ℕ) : Four K :=
  ((((leftJet E).power j).mul ((rightJet (X-C w) b).power l)).mul
    ((corrected E (X-C w) b t).power k)).mul ((fixedJet (X-C w)).power i)

structure Table (w b t : K) (E F G H : K[X]) : Prop where
  affine : E.natDegree ≤ 1
  first : F.natDegree ≤ 5
  second : G.natDegree ≤ 9
  third : H.natDegree ≤ 13
  zero : F.eval 0 = w-1
  one : F.eval 1 = w
  moment : ∀ (r j l k i n : ℕ), r ≤ 3 → l+k+i ≤ r → (16:ℤ)*j-8*l-k+8*i ≤ 8*r+23 →
    2*r+1 = j+k+n → rho n (combine F G H (probeJet w b t E j l k i) r) = 0

variable [CharZero K] [IsAlgClosed K]

omit [CharZero K] [IsAlgClosed K] in
theorem probe_exp (w : K) (hu : c+u = 1) (ha : C a*(X-C u) = C β*E)
    (hb : b = β*d) (ht : τ = β*t) (j l k i : ℕ) :
    Expansion β (probe4 a b c u w τ 0 j l k i) (j+k) (probeJet w d t E j l k i) := by
  have h := (((((left_exp hu ha).pow j).mul ((right_exp w hb).pow l)).mul
    ((corrected_exp w hu ha hb ht).pow k)).mul ((fixed_exp w β).pow i))
  simpa only [probe4,probeJet,Nat.mul_one,Nat.mul_zero,Nat.add_zero] using h

theorem Raw.table (o : Raw P Q R W f J α a b c u w τ v F G H)
    (h₀ : F.eval 0 ≠ 0) (h₁ : F.eval 1 ≠ 0) :
    ∃ β d t E L M N, β ≠ 0 ∧ w ≠ 0 ∧ w-1 ≠ 0 ∧ F = C β*L ∧ G = C β^2*M ∧
      H = C β^3*N ∧ Table w d t E L M N := by
  let β := F.eval 1-F.eval 0
  have hl : F.eval 1 = β*w := by unfold β; linear_combination o.balance
  have hr : F.eval 0 = β*(w-1) := by unfold β; linear_combination o.balance
  have hn : β ≠ 0 := fun hz => h₀ (by rw [hr,hz,zero_mul])
  have hv := o.correction hn
  subst v
  let L := C β⁻¹*F
  let M := C (β⁻¹^2)*G
  let N := C (β⁻¹^3)*H
  let E := C (a/β)*(X-C u)
  have hf : F = C β*L := by simp [L,← mul_assoc,← map_mul,hn]
  have hg : G = C β^2*M := by
    unfold M
    rw [← mul_assoc,← map_pow,← map_mul,← mul_pow,mul_inv_cancel₀ hn,one_pow,map_one,one_mul]
  have hh : H = C β^3*N := by
    unfold N
    rw [← mul_assoc,← map_pow,← map_mul,← mul_pow,mul_inv_cancel₀ hn,one_pow,map_one,one_mul]
  have he : C a*(X-C u) = C β*E := by
    unfold E
    rw [← mul_assoc,← map_mul,mul_div_cancel₀ _ hn]
  have s := o.rows
  have f' := normalized_degree s.first s.nz
  have g' := normalized_degree s.second s.nz
  have h' := normalized_degree s.third s.nz
  rw [hf,hg,hh] at s
  refine ⟨β,b/β,τ/β,E,L,M,N,hn,fun hz => h₁ (by rw [hl,hz,mul_zero]),
    fun hz => h₀ (by rw [hr,hz,mul_zero]),hf,hg,hh,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold E
    compute_degree
  · unfold L
    exact (natDegree_C_mul_le _ _).trans f'
  · unfold M
    exact (natDegree_C_mul_le _ _).trans g'
  · unfold N
    exact (natDegree_C_mul_le _ _).trans h'
  · rw [hf,eval_mul,eval_C] at hr
    exact mul_left_cancel₀ hn hr
  · rw [hf,eval_mul,eval_C] at hl
    exact mul_left_cancel₀ hn hl
  · intro r j l k i n hr hm hc ht
    exact (probe_exp w o.centers he (mul_div_cancel₀ b hn).symm
      (mul_div_cancel₀ τ hn).symm j l k i).read hn s o.twin o.clear
      (o.tests.vanish _ _ _ _ _ hr hm hc) hr ht

end J2.LightEight
