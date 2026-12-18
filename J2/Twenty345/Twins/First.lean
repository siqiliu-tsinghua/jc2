module

public import J2.Twenty345.Four

/-! # Keeping the first infinitesimal of the contraction scale -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Twins
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

universe u
variable {K : Type u} [Field K] {A : ValuationSubring K} {d a l : A}

structure First {R : Type*} [CommRing R] (φ : A →+* R) (d : A) : Prop where
  nil : (φ d)^2 = 0
  detect : ∀ x : A, φ d*φ x = 0 ↔ residue A x = 0

theorem detect [CharP (ResidueField A) 5] (hd : d ≠ 0) (hs : residue A d = 0)
    (hv : d^2 ∣ 5) {b : A} (h : ∀ {R : Type u} [CommRing R] [Nontrivial R] [CharP R 5]
      (φ : A →+* R), First φ d → φ d*φ b = 0) : residue A b = 0 := by
  let I := Ideal.span {d} * maximalIdeal A
  let φ : A →+* A ⧸ I := Ideal.Quotient.mk I
  have he (x : A) : φ d*φ x = 0 ↔ residue A x = 0 := by
    rw [← map_mul,residue_eq_zero_iff]
    constructor
    · intro hh
      obtain ⟨v,hv,hve⟩ := Ideal.mem_span_singleton_mul.mp
        (Ideal.Quotient.eq_zero_iff_mem.mp hh)
      exact mul_left_cancel₀ hd hve ▸ hv
    intro hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_mul
      (Ideal.mem_span_singleton.mpr (dvd_refl d)) hx)
  have hn : φ d ≠ 0 := by
    intro h₀
    have hh := (he 1).mp (by rw [h₀,zero_mul])
    exact one_ne_zero ((map_one _).symm.trans hh)
  let _ : Nontrivial (A ⧸ I) := ⟨φ d,0,hn⟩
  have h₂ : (φ d)^2 = 0 := by rw [sq]; exact (he _).mpr hs
  have h₅ : φ 5 = 0 := by
    obtain ⟨q,hq⟩ := hv
    rw [hq,map_mul,map_pow,h₂,zero_mul]
  let _ : CharP (A ⧸ I) 5 :=
    (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 5)).mpr (by simpa [map_ofNat] using h₅)
  exact (he b).mp (h φ ⟨h₂,he⟩)

variable {R : Type*} [CommRing R] {φ : A →+* R}

def Log (P : Polynomial A) (a l : A) : Prop :=
  (derivative (P.map (residue A))).eval (residue A a) =
    residue A l * (P.map (residue A)).eval (residue A a)

theorem Log.mul {P Q : Polynomial A} {k : A} (h : Log P a l) (g : Log Q a k) :
    Log (P*Q) a (l+k) := by
  unfold Log
  rw [Polynomial.map_mul,derivative_mul,eval_add,eval_mul,eval_mul,eval_mul,h,g,map_add]
  ring

theorem Log.zero {P : Polynomial A} (h : ConstantUnit P) (a : A) : Log P a 0 := by
  obtain ⟨b,_,hb⟩ := h
  simp [Log,hb]

theorem First.expand (f : First φ d) {P : Polynomial A} (h : Log P a l) (x : A) :
    φ (P.eval (a+d*x)) = φ (P.eval a)*(1+φ d*φ l*φ x) := by
  have he : residue A ((derivative P).eval a-l*P.eval a) = 0 := by
    rw [map_sub,map_mul,← eval_map_apply,← eval_map_apply,← derivative_map,sub_eq_zero]
    exact h
  have hh := (f.detect _).mpr he
  rw [map_sub,map_mul] at hh
  rw [← eval_map_apply,map_add,map_mul,eval_add_of_sq_eq_zero _ _ _
    (by rw [mul_pow,f.nil,zero_mul]),derivative_map,eval_map_apply,eval_map_apply]
  linear_combination φ x * hh

end J2.Twenty345.Twins
