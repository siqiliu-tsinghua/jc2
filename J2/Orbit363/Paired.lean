module

public import J2.Orbit363.Read

/-! # The common residue invariant for the two moving orbits -/

@[expose] public section
noncomputable section
namespace J2.Orbit363
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v : K} {i j k l m n d N p q D c r s M : ℕ} {w : Weight} {L : ℤ}
variable {A B T : K[X]} {α β γ δ c₀ z₁ : K} {S W : Plane K}


variable {u Λ μ ν ω θ σ ξ : K} {L₀ D₀ Z Y : K[X]}
variable {h h' : ℤ}

def localPower (z : K) : K[X] := X^3+C z*X^2+C (z^2)*X+C (z^3)
def large (z t u : K) := z*(4*z^3)^5*(z^4-t^4)^2*(z^4-u)
def small (z t u : K) := t*(4*t^3)^2*(t^4-z^4)^5*(t^4-u)

theorem quartic (z : K) : X^4-C (z^4) = (X-C z)*localPower z := by
  simp only [localPower,map_pow]
  ring

theorem local_eval (z : K) : (localPower z).eval z = 4*z^3 := by
  simp [localPower]
  ring

theorem Mixed.factors (e : Mixed f A z t u) :
    (∃ B, f = (X-C z)^5*B ∧ B.eval z = large z t u) ∧
    (∃ T, f = (X-C t)^2*T ∧ T.eval t = small z t u) := by
  constructor
  · refine ⟨X*localPower z^5*(X^4-C (t^4))^2*(X^4-C u),?_,?_⟩
    · rw [e.split,quartic z,mul_pow]; ring
    simp only [large,eval_mul,eval_pow,eval_sub,eval_C,eval_X,local_eval]
  refine ⟨X*localPower t^2*(X^4-C (z^4))^5*(X^4-C u),?_,?_⟩
  · rw [e.split,quartic t,mul_pow]; ring
  simp only [small,eval_mul,eval_pow,eval_sub,eval_C,eval_X,local_eval]

variable [CharZero K] [IsAlgClosed K]
namespace Sheet
variable (g : Sheet P Q R f J)
include g

theorem paired (e : Mixed f A z t u) (hs : Tests P Q b α β) :
    ∃ Z Y θ Λ μ ν w, Polar Z Y θ J Λ ∧ Amplitude Z ((X+C θ)^2*Y) ν ∧
      Λ = large z t u ∧ μ = small z t u ∧
      16*z^8*ν+t^2*(t^4-z^4)^2*w = 0 ∧ 3*w^3*μ^2 = -J := by
  have h₁ : large z t u ≠ 0 := by
    unfold large
    have hx := sub_ne_zero.mpr e.tx.symm
    have hy := sub_ne_zero.mpr e.zu
    simp [e.nz,hx,hy]
  have h₂ : small z t u ≠ 0 := by
    unfold small
    have hx := sub_ne_zero.mpr e.tx
    have hy := sub_ne_zero.mpr e.tu
    simp [e.tn,hx,hy]
  obtain ⟨⟨B,hB,heB⟩,⟨T,hT,ht⟩⟩ := e.factors
  obtain ⟨W,Z,Y,U,a,θ,hp,hf,hU,hu⟩ := g.read e.toQuint hs hB (heB.trans_ne h₁)
  obtain ⟨v,w,hv,hw,he⟩ := g.pair e hs (4*z^2*a)
  obtain ⟨V,hV,h₀⟩ := second_drop e.nz hU hu
  have hh := hf.read (i := 4) (by decide) hv hV
  rw [h₀,mul_assoc] at hh
  have hd : 16*z^8 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ e.nz)
  refine ⟨_,_,_,_,_,_,w,hp,remove_scale hd hh,heB,ht,by rw [mul_div_cancel₀ _ hd,he],?_⟩
  obtain ⟨F,G,S,hf₁,hg,hh',hs'⟩ := (g.toData.toFace.chart (e.order₂ rfl)
    (by decide)).contribution g.first g.second (g.toData.toFace.centered t)
      (by decide +kernel) (a := 16) (b := 3) (by decide) rfl (d := 1) rfl
      (by decide) rfl (by decide) hT hw
  rw [Nat.cast_one,div_one] at hf₁
  have hj := DoubleTests.cubic hf₁ (ht.trans_ne h₂) (by decide) rfl (.inl rfl) hg hh' hs'
  norm_num at hj
  linear_combination hj/6

end Sheet

end J2.Orbit363
