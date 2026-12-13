module

public import J2.GD.Decompose

/-!
# The polynomial negative clock (245)

After splitting f^m = J^n B the unknown L is the old rational solution
multiplied by J. Its equation is n B L' + B' L = c B J. No quotient field
or algebraic closure of a function field occurs in the equivalence.
-/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.GD

variable {K : Type*} [Field K] {f J B N D L : Polynomial K} {m n : ℕ} {c : K}

def op (n : ℕ) (B L : Polynomial K) : Polynomial K :=
  (n:Polynomial K)*B*derivative L + derivative B*L

theorem logarithm (hj : J ≠ 0) (ht : f^m = J^n*B) :
    (m:Polynomial K)*B*derivative f*J =
      f*((n:Polynomial K)*derivative J*B + J*derivative B) := by
  have hp := scaled_derivative_pow f m
  rw [ht,derivative_mul] at hp
  apply mul_left_cancel₀ (pow_ne_zero n hj)
  linear_combination -J*hp + f*B*scaled_derivative_pow J n

theorem clock_iff (hm : 0 < m) (hn : 0 < n) (hf : f ≠ 0) (hj : J ≠ 0)
    (hb : B ≠ 0) (hc : c ≠ 0) (ht : f^m = J^n*B) :
    Negative m n f L J c ↔ op n B L = C c*B*J := by
  have he := logarithm hj ht
  unfold op
  constructor
  · intro h
    apply mul_left_cancel₀ (mul_ne_zero hf hj)
    linear_combination B*h.eqn - L*he
  · intro h
    refine ⟨hm,hn,hf,hc,hj,?_⟩
    apply mul_left_cancel₀ hb
    linear_combination f*J*h + L*he

theorem polynomial_iff [CharZero K] [IsAlgClosed K] (h : Parts n (f^m) J B)
    (hm : 0 < m) (hf : f ≠ 0) (hc : c ≠ 0) :
    (∃ N D : Polynomial K, Negative m n f N D c) ↔
      ∃ L : Polynomial K, op n B L = C c*B*J := by
  have he := fun {R : Polynomial K} =>
    clock_iff (L := R) hm h.den hf h.int_ne h.frac_ne hc h.split
  constructor
  · rintro ⟨N,D,hn⟩
    obtain ⟨U,V,g,_,_,hr,hv⟩ := hn.reduce
    obtain ⟨t,ht⟩ := h.multiple hv hr
    have ht' := hv.mul (right_ne_zero_of_mul (ht ▸ h.int_ne : V*t ≠ 0))
    rw [mul_comm t V,← ht] at ht'
    exact ⟨t*U,he.mp ht'⟩
  · rintro ⟨L,hl⟩
    exact ⟨L,J,he.mpr hl⟩

theorem op_identity (n : ℕ) (B L : Polynomial K) :
    L*derivative (B*L^n) = L^n*op n B L := by
  rw [derivative_mul,mul_add,mul_left_comm L B,scaled_derivative_pow,op]
  ring

theorem op_ne (hc : c ≠ 0) (hb : B ≠ 0) (hj : J ≠ 0)
    (he : op n B L = C c*B*J) : L ≠ 0 := by
  intro hz
  apply mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hc) hb) hj
  rw [← he,hz]
  simp [op]

variable [CharZero K]

theorem op_degree (hc : c ≠ 0) (hb : B ≠ 0) (hj : J ≠ 0)
    (he : op n B L = C c*B*J) : L.natDegree = J.natDegree+1 := by
  have hl := op_ne hc hb hj he
  have hp := pow_ne_zero n hl
  have hd := op_identity n B L
  rw [he] at hd
  have hn := mul_ne_zero hp (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hc) hb) hj)
  have ht := right_ne_zero_of_mul (ne_of_eq_of_ne hd hn)
  have hpos := mt derivative_eq_zero.mpr ht
  have hg := congrArg natDegree hd
  rw [natDegree_mul hl ht,natDegree_mul hp (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hc) hb) hj),
    natDegree_mul (mul_ne_zero (C_ne_zero.mpr hc) hb) hj,natDegree_C_mul hc,
    natDegree_derivative,natDegree_mul hb hp] at hg
  rw [natDegree_mul hb hp] at hpos
  omega

theorem op_injective (hb : 0 < B.natDegree) :
    Function.Injective (op n B) := by
  intro U V he
  have hB : B ≠ 0 := by intro h; rw [h,natDegree_zero] at hb; omega
  have h₀ : op n B (U-V) = 0 := by
    unfold op at *
    rw [map_sub]
    linear_combination he
  by_contra h
  have hl := sub_ne_zero.mpr h
  have hd := op_identity n B (U-V)
  rw [h₀,mul_zero] at hd
  have hh := derivative_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left hl)
  rw [natDegree_mul hB (pow_ne_zero _ hl)] at hh
  omega

end J2.GD
