module

public import J2.Seven360.Fourth.Link
public import J2.FourClusters.Curve

/-! # Two evaluation points for the delayed satellite -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

namespace Fourth

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W Z : Plane K} {z a J r ε : K} {f M A B D E : K[X]}
    {b i j k l m n d : ℕ} {s : Finset K}

variable {w : K} {L' : ℕ → K[X]}

variable {α β u v c e : K}


open FourClusters Hankel
omit [CharZero K] [IsAlgClosed K]

theorem factor_at (A : K[X]) (W : Plane K) :
    ∃ H, W = along (atCurve A W)+moveY A*H := by
  induction W using MvPolynomial.induction_on with
  | C c => exact ⟨0,by simp⟩
  | add P Q h g =>
    obtain ⟨H,h⟩ := h
    obtain ⟨G,g⟩ := g
    exact ⟨H+G,by rw [map_add,map_add];linear_combination h+g⟩
  | mul_X P i ih =>
    obtain ⟨H,h⟩ := ih
    rw [map_mul,map_mul]
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl|rfl
    · rw [show MvPolynomial.X 0 = x K from rfl,atCurve_x,along_X]
      exact ⟨H*x K,by linear_combination x K*h⟩
    rw [show MvPolynomial.X 1 = y K from rfl,atCurve_y]
    refine ⟨along (atCurve A P)+H*y K,?_⟩
    unfold moveY at *
    linear_combination y K*h

theorem two_samples (A : K[X]) (W : Plane K) :
    ∃ g : K[X], atCurve (A+X^6) W = atCurve A W+X^6*g ∧
      x K^12 ∣ zoom 6 1 (translateY A W-along (atCurve A W)-along g*y K) := by
  obtain ⟨H,h⟩ := factor_at A W
  obtain ⟨T,t⟩ := factor_at (A+X^6) H
  refine ⟨atCurve (A+X^6) H,?_,?_⟩
  · exact (congrArg (atCurve (A+X^6)) h).trans (by simp [moveY])
  have ht := congrArg (translateY A) (h.trans (congrArg (along (atCurve A W)+moveY A*·) t))
  simp only [moveY,translateY,map_add,map_mul,map_sub,map_pow,subst_y,subst_along,along_X] at ht
  refine ⟨y K*(y K-1)*zoom 6 1 (translateY A T),?_⟩
  unfold translateY zoom
  rw [ht]
  simp only [map_sub,map_add,map_mul,map_pow,subst_y,subst_x,pow_one,subst_along]
  ring

structure Signal (P Q : Plane K) (A F : K[X]) : Prop where
  data : ∃ T, Read (translateY A P) Q T 8 400 F ∧ border T = X^8

theorem Signal.read (h : Signal P Q A f) (g : K[X]) (i : ℕ) :
    Value (translateY A P) (along g*Q) 8 400 i ((g*f).coeff i) := by
  obtain ⟨T,hT,he⟩ := h.data
  obtain ⟨R,hR,hf⟩ := RationalMinors.mult hT g
  exact ⟨_,_,hR,he,by rw [← slice_coeff,hf]⟩

theorem Signal.atIndex (h : Signal P Q A f) (i : ℕ) :
    Value (translateY A P) Q 8 400 i (f.coeff i) := by
  simpa only [map_one,one_mul] using h.read 1 i

theorem Satellite.signal (t : Satellite P Q A) (h : MonicY P 48) (W : Plane K) :
    ∃ f, Signal P (translateY A W) A f := by
  obtain ⟨_,_,hw,_⟩ := prepared h.border_monic h.border_degree (by decide) (by decide : 0 < 400) W
  obtain ⟨_,_,_,⟨T,R,hR,hT,_⟩,_⟩ := t.split (by decide : 0 < 400) ⟨_,_,hw,rfl⟩
  exact ⟨_,T,⟨_,hR,rfl⟩,hT⟩

end Fourth

end J2.Seven360
