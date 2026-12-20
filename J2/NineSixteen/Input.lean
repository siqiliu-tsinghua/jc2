module

public import J2.Cover.Orbit
public import J2.Poles.Forced
public import J2.Sixfold.Shift
public import J2.Path.Witness
public import J2.Light.Pair
public import J2.Local.Diagonal
public import J2.Local.TurnJac
public import J2.Cover.Input
public import J2.Transfer.Swap

/-! # The common regular arc and the cut of slope 11/9 at degree 400 -/

@[expose] public section
noncomputable section
namespace J2.NineSixteen
open MvPolynomial Residue
open scoped Classical

variable {K : Type*} [Field K]
    {P Q U V H G R S T : Plane K} {a b c d z J v w u β : K}
    {f g L F D A : Polynomial K} {i j k l n m e r s : ℕ}

structure Side (e : ℕ) (P : Plane K) : Prop where
  bound : Bound ordinary P (↑(e*5:ℕ))
  low : Bound (inward 11 9) P (-(11*(↑(e*4:ℕ):ℤ)))
  start : Starts P (e*4)

structure Input (P Q : Plane K) (f : Polynomial K) (J : K) : Prop where
  left : Side 9 P
  right : Side 16 Q
  arcP : Light.Deep 5 45 (subst (x K) (y K+along f) (turn 45 P))
  arcQ : Light.Deep 5 80 (subst (x K) (y K+along f) (turn 80 Q))
  nz : f.eval 0 ≠ 0
  jn : J ≠ 0
  eqn : localJac 45 80 (turn 45 P) (turn 80 Q) = C J*(x K^121*y K^2)

open Polynomial in
theorem reversed (h : Cover.Data 9 16 5 4 1 P Q f J) (hz : z ≠ 0)
    (h₀ : f.rootMultiplicity 0 = 1) (a : K) (ht : Bound ordinary (tilt a (center z P)) 45) :
    Starts (center (-z)⁻¹ (turn 45 (tilt a (center z P)))) 9 := by
  have hd : (border (tilt a (center z P))).natDegree = 45 := by
    rw [border_tilt,border_center,natDegree_comp,natDegree_X_add_C,mul_one,
      h.axis.first,natDegree_pow,h.degree]
  have ho : (border (turn 45 (tilt a (center z P)))).rootMultiplicity (-z)⁻¹ = 9 := by
    have ht' : Bound ordinary (tilt a (center z P)) (↑(45:ℕ)) := ht
    change (border (turn (↑(45:ℕ)) (tilt a (center z P)))).rootMultiplicity (-z)⁻¹ = 9
    rw [ht'.turn_border_eq,← hd,← reverse,order_reverse _ (neg_ne_zero.mpr hz),border_tilt,
      border_center,h.axis.first,order_comp (pow_ne_zero 9 h.monic.ne_zero)
        (by simp),Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C,neg_add_cancel,order_pow h.monic.ne_zero,h₀]
  have hn : border (turn 45 (tilt a (center z P))) ≠ 0 := fun he => by simp [he] at ho
  exact row_center_starts hn ho

theorem input [CharZero K] [IsAlgClosed K]
    (h : Routed P Q H z 9 16 20 5 20 5 5 1 5 4 4 ⟨20,5,[]⟩) :
    ∃ (U V : Plane K) (f : Polynomial K) (J : K), Input U V f J := by
  have g := h.toBranch
  obtain ⟨U,V,J,t⟩ := Cover.input g (by decide) rfl (by decide)
    (by decide) (by norm_num; intros; omega)
  obtain ⟨a,ha,ho,_⟩ := Cover.orbit g
  obtain ⟨F,G,path,w,tie⟩ := (t.chart (ho a rfl) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).forced (a := 11) (b := 9) (by decide +kernel)
    (by decide) (by decide)
  obtain ⟨b,rfl,rfl⟩ := Sixfold.linear path tie (by decide)
  obtain ⟨j,hj,eqn⟩ := w.equation
  have hb {l : ℤ} {A : Plane K} (hs : Bound ordinary A l) :
      Bound ordinary (tilt b (center a A)) l :=
    (hs.subst (bound_x _ _) (bound_center (by decide) a)).tilt (by decide) b
  have hu := hb t.first
  have hv := hb t.second
  have hs := turn_source_pow hu hv eqn (m := 2) (by decide)
  have he := reversed t ha (by have := Cover.positive_zero g; omega) b hu
  obtain ⟨p,hp,h₁,h₂⟩ := Light.unit_arc (a := 5) (E := 45) (F := 80) (c := 4)
    he (by decide) (by decide) (by decide) (W := C (-j)*y K^2)
    (hs.trans (by ring)) (by simp [ha,hj]) (by decide +kernel)
  exact ⟨_,_,p,-j,⟨hu,tie.first,w.first⟩,⟨hv,tie.second,w.second⟩,h₁,h₂,
    hp.trans_ne (inv_ne_zero (neg_ne_zero.mpr ha)),neg_ne_zero.mpr hj,hs⟩

end J2.NineSixteen
