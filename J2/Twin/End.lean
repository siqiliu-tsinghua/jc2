module

public import J2.Twin.Spacing
public import J2.Poles.Factors

/-! # Incompatible sixth powers of the spacing on the opposite side -/

@[expose] public section
noncomputable section
namespace J2.Twin
open Polynomial Poles

variable {K : Type*} [Field K] [CharZero K] {P Q U V T H : Plane K} {f g S : Polynomial K}
    {z w p l α J D x : K}

theorem position (h : Clock 4 5 f S 1) (hf : f.Monic) (hd : f.natDegree = 5)
    (he : f = X^1*(X-C l)^1*(X-C z)^3) (hl : l ≠ 0) (hz : z ≠ 0) (h₀ : l ≠ z) :
    3*l^2-7*l*z+7*z^2 = 0 := by
  obtain ⟨b,hb⟩ := GD.pair h hf (by rw [hd]) (by decide) (by decide) (by decide)
    he hl hz h₀.symm
  have h₁ := hb 1 (by decide) (by decide)
  have h₂ := hb 2 (by decide) (by decide)
  push_cast at h₁ h₂
  linear_combination (-l+7*z+5*b)/2*h₁-5/2*h₂

theorem incompatible (hl : l ≠ 0) (hj : J ≠ 0) (hp : 3*l^2-7*l*z+7*z^2 = 0)
    (ha : (z*(z-l))^3 = (D^2)^3)
    (h₁ : 3*l^4*x = -J*(7*l-14*z)) (h₂ : 21*D^3*(-x) = -(-J)*(-25)) : False := by
  have hd : 343*D^6 = -27*l^6 := by
    have he := congrArg (fun t : K => t^3)
      (show 7*(z*(z-l)) = -3*l^2 by linear_combination hp)
    linear_combination he - 343*ha
  let a := 7*l-14*z
  have hb : 21*D^3*a = -75*l^4 := by
    apply mul_left_cancel₀ hj
    unfold a
    linear_combination 21*D^3*h₁+3*l^4*h₂
  have hc : a^2 = -35*l^2 := by unfold a; linear_combination 28*hp
  have he := congrArg (fun t : K => t^2) hb
  apply pow_ne_zero 8 hl
  linear_combination (441*D^6*hc - 45*l^2*hd - he)/4410

variable [IsAlgClosed K]

theorem Front.last (h : Front P Q f J) (hp : Level (dir 1 1) P 20) (hq : Level (dir 1 1) Q 30)
    (hz : f.rootMultiplicity z = 3) (u : Away P Q U V T g α J 1 1 5 4 3) : False := by
  obtain ⟨w,p,hwp,hw,hp,ha⟩ := h.both hp hq hz u
  have hn : z ≠ 0 := by intro ht; rw [ht,h.zero] at hz; contradiction
  obtain ⟨l,hl,h₀,he⟩ := three_roots h.monic h.deg h.zero hz hn
  have hf : f = X^1*(X-C l)^1*(X-C z)^3 := by rw [he]; ring
  have hg := pair_roots u.side.monic u.side.degree hp hw hwp.symm
  obtain ⟨S,hS⟩ := h.clock
  have hq' := position hS h.monic h.deg hf hl hn h₀
  obtain ⟨A,B,hA,hB,hb⟩ := h.matching u
  obtain ⟨L,hL,hL',hL''⟩ := left_clock hq' hf
  obtain ⟨R,hR,hR',hR''⟩ := right_clock hg
  have h₁ := hA.ninth h.monic h.deg hz hL hL'
  have h₂ := hB.ninth u.side.monic u.side.degree hw hR hR'
  rw [hL''] at h₁
  rw [hb,hR''] at h₂
  apply incompatible hl h.jn hq' _ h₁ h₂
  rw [amplitude_factor he,amplitude_factor (hg.trans (mul_comm _ _))] at ha
  simpa using ha

theorem exclude3 {l : ℕ} (h : Branch P Q H z 60 2 3 20 5 5 1 5 4 3)
    (s : PositiveSide P Q U 2 3 60 50 10 20 5 6 1 l 10 5) : False := by
  obtain ⟨_,_,_,_,g,hp,hq,ht⟩ := input h s
  obtain ⟨_,_,_,_,_,u|u|u⟩ := g.away
  · exact g.last hp hq ht u
  · exact g.half hp hq ht u
  · exact g.quarter hp hq ht u

end J2.Twin
