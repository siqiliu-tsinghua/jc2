module

public import J2.Seven360.Double.Scale

/-! # Leading coefficients in the three-fold cover -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

namespace Double

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W Z : Plane K} {z a J r ε : K} {f M A B D E : K[X]}
    {b i j k l m n d : ℕ} {s : Finset K}

variable {w : K} {L' : ℕ → K[X]}


open Minors RationalMinors

section
variable {u v : K}

omit [CharZero K] [IsAlgClosed K] in
theorem spot (h : X^k ∣ f) : At k f (f.coeff k) := by
  obtain ⟨D,hd⟩ := h
  have hh : At k f (D.eval 0) := ⟨D,hd,rfl⟩
  rwa [hh.coeff]

omit [CharZero K] [IsAlgClosed K] in
theorem spotted (h : At k f v) : X^k ∣ f := by
  obtain ⟨D,hd,_⟩ := h;exact ⟨D,hd⟩

omit [CharZero K] [IsAlgClosed K] in
theorem combine (h : At i f u) (g : At j M v) : At (i+j) (f*M) (u*v) := by
  obtain ⟨B,rfl,rfl⟩ := h
  obtain ⟨D,rfl,rfl⟩ := g
  exact ⟨B*D,by rw [pow_add];ring,eval_mul⟩

omit [CharZero K] [IsAlgClosed K] in
theorem index_zero (f : K[X]) : At 0 f (f.eval 0) := ⟨f,by simp,rfl⟩

omit [CharZero K] [IsAlgClosed K] in
theorem at_degree (h : At i f u) (hu : u ≠ 0) : f ≠ 0 ∧ f.natTrailingDegree = i := by
  have hn : f.coeff i ≠ 0 := h.coeff.trans_ne hu
  have hf : f ≠ 0 := fun he => hn (by rw [he,coeff_zero])
  exact ⟨hf,(natTrailingDegree_le_of_ne_zero hn).antisymm (xt_of_dvd hf (spotted h))⟩

omit [CharZero K] [IsAlgClosed K] in
theorem cancel_spot (h : At i f u) (hu : u ≠ 0) (hd : X^n ∣ A-f*M)
    (hN : i+j < n) (hA : X^(i+j) ∣ A) :
    X^j ∣ M ∧ A.coeff (i+j) = u*M.coeff j := by
  obtain ⟨hf,hf'⟩ := at_degree h hu
  have H : X^(i+j) ∣ f*M :=
    (dvd_sub_right hA).mp ((pow_dvd_pow X hN.le).trans hd)
  have hm : X^j ∣ M := by
    by_cases he : M = 0
    · rw [he];exact dvd_zero _
    have ht := xt_of_dvd (mul_ne_zero hf he) H
    rw [natTrailingDegree_mul hf he,hf'] at ht
    exact dvd_of_xt (by omega)
  exact ⟨hm,((combine h (spot hm)).congr hd hN).coeff⟩

def pole (j : ℕ) := (2*j+1)/3
def phase (j : ℕ) := 6+2*j-3*pole j

omit [CharZero K] [IsAlgClosed K] in
theorem resample {t : ℤ}
    (g : Change (-3) 2 (t+12-8+2+j*2) D E)
    (hu : u ≠ 0) (hd' : At k B u)
    (ht : 3*(d:ℤ)+t = k) (hj : j ≤ 12) (hlo : 24 ≤ d)
    (hm : X^5 ∣ M) (hn : k+8 ≤ n) (he : X^n ∣ E-B*M) :
    At (d-pole j) D (u*M.coeff (phase j)) := by
  have hh : X^(k+5) ∣ E := by
    rw [← sub_add_cancel E (B*M)]
    refine dvd_add ((pow_dvd_pow X (by omega : k+5 ≤ n)).trans he) ?_
    rw [pow_add];exact mul_dvd_mul (spotted hd') hm
  have hlow : X^(k+phase j) ∣ E := by
    refine X_pow_dvd_iff.mpr fun i hi => ?_
    by_contra hl
    obtain ⟨l,hl',_⟩ := g.back hl
    exact hl (X_pow_dvd_iff.mp hh i (by unfold phase pole at hi;omega))
  have hval := (cancel_spot hd' hu he (by unfold phase pole;omega : k+phase j < n) hlow).2
  rw [transport g (i := d-pole j) (by decide) (by unfold phase pole;omega)] at hval
  rw [← hval]
  apply spot
  refine X_pow_dvd_iff.mpr fun i hi => ?_
  by_contra hl
  obtain ⟨l,hl',hv⟩ := g.hit (by decide) hl
  exact hv (X_pow_dvd_iff.mp hh _ (by unfold pole at hi;omega))

end

end Double

end J2.Seven360
