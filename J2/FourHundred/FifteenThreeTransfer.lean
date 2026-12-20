module

public import J2.FourHundred.FifteenThreeArguments

/-! # The two bounds of weight (5,4) after the same translation -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.FifteenThree
open Polynomial Residue Cluster Poles
open scoped Classical

variable {K : Type*} [Field K]
  {P Q U V H G R S T B : Plane K} {f g L : K[X]} {a b z J v w u κ t : K}
  {i j l k m n p q d N : ℕ}

open TwoRoots

variable {W : Plane K}

private theorem undo {F : Type*} [Field F] {s Z B : F} (h : Panel P m f L)
    (e : Reversed P R m g) (φ : K →+* F) (hs : s ≠ 0) (hz : Z ≠ 0)
    (ht : atPair φ (s^5*Z)⁻¹ B (parameter g) = (s^25*Z)⁻¹) :
    s^(400*m)*atPair φ (s^5*Z)⁻¹ B R = atPair φ (s^20) (s^25*Z) P := by
  have hn : (s^25*Z)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero (pow_ne_zero _ hs) hz)
  have he := eval_reverse h e φ _ _ hn ht
  rw [inv_inv,show (s^5*Z)⁻¹/(s^25*Z)⁻¹ = s^20 by field_simp] at he
  apply mul_left_cancel₀ (pow_ne_zero (20*m) hn)
  rw [← he,← mul_assoc,show 400*m = 20*(20*m) by omega,pow_mul s,← mul_pow,
    show (s^25*Z)⁻¹*s^20 = (s^5*Z)⁻¹ by field_simp]

theorem Panel.pole (h : Panel P m f L) (e : Reversed P R m g)
    (hg : g.natDegree ≤ 3) (hz : embed K (outerArc L) ≠ 0) :
    let s := embed K (x K)
    let Z := embed K (outerArc L)
    ∃ T, s^(3*m)*atPair (base K) (s^5*Z)⁻¹ (embed K (firstOuter L g)/s^5) R = embed K T := by
  intro s Z
  obtain ⟨T,hT⟩ := h.deep_outer
  have he := congrArg (embed K) hT
  rw [map_subst,map_pow,map_mul,map_pow,map_mul,map_pow] at he
  have hu := undo h e (base K) (sx_ne K) hz (eval_parameter hg L hz)
  refine ⟨T,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero (397*m) (sx_ne K))
  dsimp only [s,Z]
  rw [← mul_assoc,← pow_add,show 397*m+3*m = 400*m by omega,hu]
  exact he

theorem Panel.transferred {p : K[X]} (h : Panel P m f L) (e : Reversed P R m g)
    (hg : Inverse f g p) (k : OuterShift (firstOuter L g) (secondOuter L g) W a b z) :
    Bound (dir 5 4) (translateY (displacement a b z) (exchange m R)) ↑(8*m:ℕ) := by
  obtain ⟨ha,hz,hb⟩ := k.argument
  obtain ⟨T,he⟩ := h.pole e hg.small hz
  obtain ⟨u,hu,hu'⟩ := k.input
  obtain ⟨v,hv,hv'⟩ := k.output
  apply arc_bound (H:=firstOuter L g^m*T) hu' hv' hu hv
  rw [k.evaluate,eval_exchange (h.limits hg e) _ ha,hb,map_mul,map_pow,← he]
  rw [div_pow,← pow_mul,show 8*m = 5*m+3*m by omega,pow_add]
  have := sx_ne K
  field_simp

end J2.FourHundred.FifteenThree
