module

public import J2.FourHundred.FifteenTwoSplit
public import J2.FourHundred.FifteenTwoScale

/-! # Transport to the actual coordinates of a triple point -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.FifteenTwo
open QuarticOrbit
open Polynomial Residue Poles Cluster
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q U V H G R S T B : Plane K} {f g L : K[X]} {a b z J v w u κ t : K}
  {i j l k m n p q d N : ℕ}

abbrev focusP (P : Plane K) := focus 7 5 (2*3) P
abbrev focusQ (Q : Plane K) := focus 7 5 (5*3) Q

structure Point (P Q U V : Plane K) (u κ J : K) : Prop where
  path : Shifts 2 5 7 3 P Q U V
  tie : Tie U V 2 5 3 7 5
  signal : Jet.Signals (focusP U) (focusQ V) u κ J

omit [CharZero K] [IsAlgClosed K] in
theorem path_jac (h : Shifts 2 5 7 3 P Q U V)
    (e : localJac 10 25 P Q = MvPolynomial.C J*x K^28) :
    localJac 10 25 U V = MvPolynomial.C J*x K^28 := by
  induction h with
  | refl => exact e
  | push _ _ _ _ _ ih =>
    rw [localJac_subst_y,ih,map_mul,subst_C,map_pow,subst_x]
    simp [shiftY,x,y]

theorem tip (h : Chart P Q 2 5 5 7 3) :
    ∃ U V, Shifts 2 5 7 3 P Q U V ∧ Chart U V 2 5 5 7 3 ∧ Tie U V 2 5 3 7 5 :=
  h.forced (by decide +kernel) (by decide) rfl

theorem point (h : Chart P Q 2 5 5 7 3)
    (e : localJac 10 25 P Q = MvPolynomial.C J*x K^28) (hn : J ≠ 0)
    (hp : (border P).coeff 6 = a) (hq : (border Q).coeff 15 = b)
    (ha : a ≠ 0) (hb : b ≠ 0) (hk : (border P).coeff 7 = a*κ) :
    ∃ U V, Point P Q U V (a^3/b) κ J := by
  obtain ⟨U,V,path,_,g⟩ := tip h
  have ht := inward_source g.first g.second (path_jac path e)
  have hj : localJac 8 20 (focusP U) (focusQ V) = MvPolynomial.C (5*J) := by
    change localJac 8 20 (focusP U) (focusQ V) = MvPolynomial.C ((((5:ℕ):ℤ):K)*J)*x K^0 at ht
    simpa using ht
  have sp : Jet.Strip (focusP U) 6 := by simpa using Jet.strip g.first 1
  have sq : Jet.Strip (focusQ V) 15 := by simpa using Jet.strip g.second 1
  refine ⟨_,_,path,g,Jet.signals sp sq ?_ ?_ ha hb ?_ hj hn⟩
  · rw [focusP,g.first.focus_read (q:=0) (by decide) rfl,← coeffX_coeff,coeffX_zero,
      path.border_eq.1,hp]
  · rw [focusQ,g.second.focus_read (q:=0) (by decide) rfl,← coeffX_coeff,coeffX_zero,
      path.border_eq.2,hq]
  · rw [focusP,g.first.focus_read (q:=0) (by decide) rfl,← coeffX_coeff,coeffX_zero,
      path.border_eq.1,hk]

end J2.FourHundred.FifteenTwo
