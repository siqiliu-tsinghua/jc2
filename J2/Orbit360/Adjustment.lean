module

public import J2.Orbit360.OcticWeights
public import J2.Local.Improve

/-! # Lifting a quadratic output correction to the eighteenfold column -/

@[expose] public section
noncomputable section
namespace J2.Orbit360
open Polynomial Residue Poles Cluster DoubleSix

variable {K : Type*} [Field K] {P Q R B V H Z T U : Plane K}
    {a b m n i j k l t r N M : ℕ} {c v : K} {w : Weight} {e : ℤ}


variable {f : K[X]} {J z : K}

def fixQ (d : ℕ) (c : K) (P Q : Plane K) := Q - MvPolynomial.C c * (x K^d*P)

theorem fix_face (h : Face 3 4 n i j P Q f J) (c : K) : Face 3 4 n i j P (fixQ n c P Q) f J := by
  refine ⟨h.left,h.right,h.coprime,h.dp,h.bound,h.monic,h.degree,h.clock,h.first,?_,h.jn,?_⟩
  · simp [fixQ,h.second,h.dp.ne']
  have he : n = (↑(4*n:ℕ)-↑(3*n:ℕ):ℤ).toNat := by omega
  have ht := localJac_pad (show (↑(3*n:ℕ):ℤ) ≤ ↑(4*n:ℕ) by omega) (↑(3*n:ℕ)) P P
  rw [← he,show localJac (↑(3*n:ℕ)) (↑(3*n:ℕ)) P P = 0 by unfold localJac; ring,
    mul_zero] at ht
  rw [fixQ,localJac_sub,localJac_C_mul,ht,mul_zero,sub_zero,h.equation]

theorem Mother.fix (h : Mother 8 P Q f J z) (hp : Level (dir 1 1) P 54)
    (hq : Level (dir 1 1) Q 72) (c : K) :
    Mother 8 P (fixQ 18 c P Q) f J z ∧ Level (dir 1 1) (fixQ 18 c P Q) 72 := by
  have ha : WeightTest P 54 := ⟨hp,h.parityP⟩
  have hb : WeightTest Q 72 := ⟨hq,h.parityQ⟩
  have hx : WeightTest (x K^18) 18 := ⟨(bound_x K _).pow 18,WeightTest.X.parity.pow 18⟩
  have hh := hb.sub ((WeightTest.const c).mul (hx.mul ha)) (by decide) (by decide)
  exact ⟨⟨fix_face h.toFace _,h.nz,h.fixed,h.heavy,h.light,h.parityP,hh.parity⟩,hh.level⟩

theorem fix_bound (t : Tie P Q 3 4 8 2 1) (c : K) :
    Bound (inward 2 1) (fixQ 18 c P Q) (-64) :=
  t.second.sub (((((bound_x _ _).pow 18).mul t.first).C_mul c).mono (by decide))

theorem fix_focus (t : Tie P Q 3 4 8 2 1) (c : K) :
    focus 2 1 32 (fixQ 18 c P Q) = fixQ 2 c (focus 2 1 24 P) (focus 2 1 32 Q) := by
  have h₁ : Bound (inward 2 1) P (-(↑(48:ℕ):ℤ)) := t.first
  have h₂ : Bound (inward 2 1) Q (-(↑(64:ℕ):ℤ)) := t.second
  have h₃ : Bound (inward 2 1) (fixQ 18 c P Q) (-(↑(64:ℕ):ℤ)) := fix_bound t c
  have h (V : Plane K) (m : ℕ) (hv : Bound (inward 2 1) V (-(↑(2*m:ℕ):ℤ))) :
      zoom 2 1 V = x K^(2*m)*focus 2 1 m V := by
    rw [focus,← Nat.cast_mul]
    exact zoom_eq (a := 2) (b := 1) hv
  have ht := h _ 32 h₃
  rw [fixQ,map_sub,map_mul,map_mul,map_pow,h _ 24 h₁,h _ 32 h₂,zoom,subst_x,subst_C] at ht
  apply mul_left_cancel₀ (pow_ne_zero (2*32) (show x K ≠ 0 from MvPolynomial.X_ne_zero _))
  rw [fixQ,← ht,fixQ]
  ring

theorem fix_scaled (t : Tie P Q 3 4 8 2 1) (α β : K) (hb : β ≠ 0) (c : K) :
    MvPolynomial.C β*focus 2 1 32 (fixQ 18 (c*α/β) P Q) =
    fixQ 2 c (MvPolynomial.C α*focus 2 1 24 P) (MvPolynomial.C β*focus 2 1 32 Q) := by
  rw [fix_focus t,fixQ,fixQ]
  have hh := congrArg (MvPolynomial.C (σ := Fin 2)) (div_mul_cancel₀ (c*α) hb)
  rw [map_mul,map_mul MvPolynomial.C c] at hh
  linear_combination -x K^2*focus 2 1 24 P*hh

end J2.Orbit360
