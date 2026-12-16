module

public import J2.SixPair.Residual
public import J2.Approx.Nonzero

/-! # Translating the two outputs and shearing the cubic while preserving both faces -/

@[expose] public section
noncomputable section
namespace J2.SixPair
open Polynomial Poles Residue

variable {K : Type*} [Field K] {P Q H T R U V W : Plane K} {f M : K[X]}
  {J a b z u v w : K} {γ i d k : ℕ}

def left (a : K) (P : Plane K) := P - MvPolynomial.C a*x K^14
def right (b u : K) (P Q : Plane K) :=
  Q - MvPolynomial.C b*(x K^7*P) - MvPolynomial.C u*x K^21

def tail (v : K) (P Q : Plane K) := Q^2-P^3-MvPolynomial.C v*(x K^28*P)

theorem constant_bracket (P : Plane K) (E : ℤ) (n : ℕ) :
    localJac E n P (x K^n) = 0 := by
  have he := localJac_pad (by omega : (0:ℤ) ≤ n) E P 1
  rw [sub_zero,Int.toNat_natCast,mul_one,show localJac E 0 P 1 = 0 by simp [localJac,radial],
    mul_zero] at he
  exact he

theorem shifted_bracket (P Q : Plane K) (a b u : K) :
    localJac 14 21 (left a P) (right b u P Q) = localJac 14 21 P Q := by
  have hc : ∀ R : Plane K, localJac 21 14 R (x K^14) = 0 :=
    fun R => constant_bracket R _ 14
  have hd : localJac 14 21 P (x K^21) = 0 := constant_bracket P _ 21
  have he : localJac 14 21 P (x K^7*P) = 0 := by
    have ht := localJac_pad (by decide : (14:ℤ) ≤ 21) 14 P P
    rw [show localJac 14 14 P P = 0 by unfold localJac; ring,mul_zero] at ht
    exact ht
  rw [left,localJac_swap,localJac_sub,localJac_C_mul,hc,mul_zero,sub_zero,localJac_swap,
    neg_neg,right,localJac_sub,localJac_sub,localJac_C_mul,localJac_C_mul,he,hd]
  ring

theorem shifted_table (h : Table P Q R 28 42 1) (a b u : K) :
    ∃ W, Table (left a P) (right b u P Q) W 28 42 1 := by
  have hm : MonicY (left a P) 28 := by
    refine ⟨h.monic.bound.sub ((((bound_x K _).pow 14).C_mul a).mono (by decide)),?_⟩
    simp [left,slice_sub,slice_scale,slice_x_pow,h.monic.top]
  have hp : Bound (dir 1 1) P 28 := h.first
  have hq : Bound (dir 1 1) Q 42 := h.second
  have hx := bound_x K (dir 1 1)
  exact table hm (by decide) (by decide : 0 < 1)
    (hp.sub (((hx.pow 14).C_mul a).mono (by decide)))
    ((hq.sub ((((hx.pow 7).mul hp).C_mul b).mono (by decide))).sub
      (((hx.pow 21).C_mul u).mono (by decide)))

theorem shifted_side (hs : Data.DoubleSide P 28 14 z) (a : K) :
    Data.DoubleSide (left a P) 28 14 z := by
  rcases hs with ⟨rfl,h⟩|⟨hn,h₀,h₁⟩
  · exact .inl ⟨rfl,Bound.sub h (((bound_x K (dir 2 1)).pow 14).C_mul a)⟩
  have hh : faceCol (dir 1 1) (↑(28:ℕ)) (left a P) = faceCol (dir 1 1) (↑(28:ℕ)) P := by
    rw [faceCol,left,map_sub,(((bound_x K (dir 1 1)).pow 14).C_mul a).face_zero (by decide),
      sub_zero]; rfl
  exact .inr ⟨hn,by rw [hh,h₀],by rw [hh,h₁]⟩

theorem complete [CharZero K] (h : x K^29 ∣ residual P Q a b u v) :
    ∃ l t c d : K, x K^29 ∣ tail d (left l P) (right t c P Q) := by
  let t := a/2
  let c := u/2
  let l := -(b+t^2)/3
  let d := v+2*t*c-3*l^2
  have h₁ : a = 2*t := by unfold t; ring
  have h₂ : b = -3*l-t^2 := by unfold l; ring
  have h₃ : u = 2*c := by unfold c; ring
  have h₄ : v = d-2*t*c+3*l^2 := by unfold d; ring
  rw [h₁,h₂,h₃,h₄] at h
  obtain ⟨S,hS⟩ := h
  refine ⟨l,t,c,d,S+MvPolynomial.C (c^2+l^3+d*l)*x K^13,?_⟩
  rw [mul_add,← hS]
  simp only [tail,residual,left,right,map_mul,map_sub,map_pow,map_ofNat,map_add,map_neg]
  ring

theorem Frame.prepare [CharZero K] [IsAlgClosed K] (h : Frame 1 P Q R f J)
    (hs : Data.DoubleSide P 28 14 z) :
    ∃ U V W v T, Frame 1 U V W f J ∧ Data.DoubleSide U 28 14 z ∧ tail v U V = x K^29*T := by
  obtain ⟨a,b,u,v,ht⟩ := h.correct (h.pair hs)
  obtain ⟨l,t,c,d,T,hT⟩ := complete ht
  obtain ⟨W,hw⟩ := shifted_table h.table l t c
  have g : Face 2 3 7 6 14 (left l P) (right t c P Q) f J := by
    refine ⟨h.toData.left,h.toData.right,h.coprime,h.dp,h.bound,h.monic,h.degree,h.clock,
      ?_,?_,h.jn,(shifted_bracket P Q l t c).trans h.equation⟩
    · simp [left,h.first]
    simp [right,h.second]
  exact ⟨_,_,_,d,T,⟨g.withTable hw,h.toSites⟩,shifted_side hs _,hT⟩

end J2.SixPair
