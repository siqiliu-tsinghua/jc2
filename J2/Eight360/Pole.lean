module

public import J2.Eight360.Input

/-! # From the order at zero to equality at infinity -/

@[expose] public section
noncomputable section
namespace J2.Eight360
open Polynomial Poles Residue
open scoped Classical

open Minors
variable {K : Type*} [Field K] {P Q H U V T : Plane K} {f g : K[X]} {J z w u a b : K}
    {h i j k l m n d : ℕ} {M L : ℕ → K[X]}
variable [CharZero K] [IsAlgClosed K]

def Leading (P Q : Plane K) (N h i : ℕ) : Prop :=
  ∀ {B L}, Minors.Table P Q B 60 N 2 L → border B = border P →
    X^i ∣ (principal L h).det ∧ (principal L h).det.coeff i ≠ 0

theorem Input.tight {e r s : ℤ} (t : Input P Q) (hh : 1 ≤ h) (hh' : h ≤ 3)
    (hp : Bound (dir (-1) e) P r) (hq : Bound (dir (-1) e) Q s)
    (hu : (slice (reindex (dir (-1) e) r 1 P) 60).eval 0 = 1)
    (hl : Leading (reindex (dir (-1) e) r 1 P) (reindex (dir (-1) e) s 1 Q) n h l)
    (he : (h:ℤ)*(s-r)+h*h*e = l+3*h*h) :
    Tight (atInfinity 240 P) (atInfinity 360 Q) h := by
  obtain ⟨A,M,ha,ht⟩ := RationalMinors.rows (m := 60) (Q := Q) t.first (by decide) t.top 2
  have hd := mul_ne_zero ha t.top
  obtain ⟨hn,ho⟩ := ht.origin t.first (by decide) hp hq hu hd hh' hl
  have hx : h*(A*slice P 60).natDegree ≤ (principal M h).det.natDegree+3*h*h := by
    apply RationalMinors.single hd hn
    · interval_cases h <;> norm_num at he ho ⊢ <;> omega
    intro v hv
    have hm := t.light hv
    have hf := ht.finite t.keller t.first hd hh' hn (hm.trans_lt (by decide))
    interval_cases h <;> norm_num at hf ⊢ <;> omega
  obtain ⟨c,hc,hc'⟩ := t.origin
  have hv : (slice (atInfinity 240 P) 60).eval 0 ≠ 0 := by
    rw [slice_border,hc',coeff_C_mul,coeff_X_pow_self,mul_one]
    exact hc
  obtain ⟨B,L,i,hL,hb,hi,hle⟩ := ht.reverse t.first (by decide) t.infinity t.infinity' hv
    hd hh' hn hx 5000
  change border (atInfinity 240 P) = C ((slice (atInfinity 240 P) 60).eval 0)*border B at hb
  rw [slice_border,hc',coeff_C_mul,coeff_X_pow_self,mul_one] at hb
  exact ⟨B,L,i,hL,(mul_left_cancel₀ (C_ne_zero.mpr hc) hb).symm,hi,
    by interval_cases h <;> norm_num at hle ⊢ <;> omega⟩

omit [CharZero K] [IsAlgClosed K] in
theorem unit (hf : Face 2 3 n m 30 P Q f J) : (slice P 60).eval 0 = 1 := by
  rw [slice_border,hf.first,← show (f^2).natDegree = 60 by
    rw [natDegree_pow,hf.degree],coeff_natDegree]
  exact (hf.monic.pow _).leadingCoeff

end J2.Eight360
