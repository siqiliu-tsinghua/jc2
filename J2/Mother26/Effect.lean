module

public import J2.Mother26.Variation
public import J2.Mother26.Probes
public import J2.Fourteen23.Translation

/-! # Integrating the first variation by parts

The parameter j counts the powers of the quotient denominator cleared
from the test. Each contributes its logarithmic derivative at the base. -/

@[expose] public section
noncomputable section
namespace J2.Mother26
open Polynomial Residue

variable {K : Type*} [Field K] {P Q F G : Plane K} {v α j r s u z c B E : K}

def effect (v α j : K) (F : Plane K) : K[X] :=
  21*(4*coeffX F 1-4*C j*(2*X)*border F-4*fieldPoly v α*derivative (border F)
    -5*derivative (fieldPoly v α)*border F)

def Measured (P Q : Plane K) (u v α j : K) (F : Plane K) (r : K) :=
  Amplitude (border P) (effect v α j F*border Q) (4*u*r)

theorem Measured.add (h : Measured P Q u v α j F r) (k : Measured P Q u v α j G s) :
    Measured P Q u v α j (F+G) (r+s) := by
  have he : effect v α j (F+G) = effect v α j F + effect v α j G := by
    simp only [effect,coeffX_add,map_add]; ring
  rw [Measured,he,add_mul,mul_add]
  exact Amplitude.add h k

theorem Measured.scale (h : Measured P Q u v α j F r) (b : K) :
    Measured P Q u v α j (MvPolynomial.C b*F) (b*r) := by
  have he : effect v α j (MvPolynomial.C b*F) = C b*effect v α j F := by
    rw [effect,effect,first_product,← border_dx (MvPolynomial.C b),map_mul,border_C,MvPolynomial.pderiv_C,
      map_zero,derivative_mul,derivative_C]
    ring
  rw [Measured,he,mul_assoc,mul_left_comm _ b]
  exact Amplitude.scale h b

theorem Measured.shift (h : Measured P Q u v α j F r) (B E : K) :
    Measured P Q u v α (j+1) (Test.D₂ B E*F) r := by
  have hd : border (Test.D₂ B E) = 1 := by simp [Test.D₂]
  have hc : coeffX (Test.D₂ B E) 1 = 2*X := by
    rw [← border_dx]
    simp [Test.D₂,Test.W,x,map_ofNat]
  have he : effect v α (j+1) (Test.D₂ B E*F) = effect v α j F := by
    rw [effect,effect,first_product,map_mul,hd,hc,one_mul,one_mul,map_add,map_one]
    ring
  rwa [Measured,he]

theorem Variation.zero (h : Variation P Q z v α c) (hd : (border P).natDegree = 22)
    (ht : AtIndex P (F*Q) 22 160 1 0) (u : K) : Measured P Q u v α 0 F 0 := by
  have ha := ht.amplitude (by decide) (by decide) hd (.inl rfl) (by intro; contradiction)
  rw [first_product,map_mul] at ha
  obtain ⟨r,hr⟩ := Fourteen23.amp (A := border P) (by omega) (effect v α 0 F*border Q)
  have hh := Amplitude.deriv (A := border P) (by omega) (fieldPoly v α*border F*border Q)
  have he : 84*0 = r+84*0 := by
    apply (ha.scale 84).unique
    apply (hr.extend.add (hh.scale 84)).congr
    refine ⟨-42*C c*border F,?_⟩
    simp only [effect,map_zero,map_ofNat,derivative_mul]
    linear_combination 21*border P*border F*h.large-42*border F*border Q*h.small
  rw [show r = (0:K) by simpa using he.symm] at hr
  rw [Measured,mul_zero]
  exact hr

variable [CharZero K]

theorem Measured.unique {t : K} (h : Measured P Q u v α j F r)
    (hu : u ≠ 0) (h₀ : Measured P Q u v α j F t) : r = t :=
  mul_left_cancel₀ (mul_ne_zero (by norm_num) hu) (Amplitude.unique h h₀)

end J2.Mother26
