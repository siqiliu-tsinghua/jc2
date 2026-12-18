module

public import J2.Orbit363.Read

/-! # Moment conditions in the absence of a double orbit -/

@[expose] public section
noncomputable section
namespace J2.Orbit363
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v : K} {i j k l m n d N p q D c r s M : ℕ} {w : Weight} {L : ℤ}
variable {A B T : K[X]} {α β γ δ c₀ z₁ : K} {S W : Plane K}


variable {u Λ μ ν ω θ σ ξ : K} {L₀ D₀ Z Y : K[X]}
variable {h h' : ℤ}

variable [CharZero K] [IsAlgClosed K]

namespace Sheet
variable (g : Sheet P Q R f J)
include g

theorem alone (e : Quint f A z) (hs : Tests P Q b α β) (hn : ∀ t : K, f.rootMultiplicity t ≠ 2) :
    ∃ Z Y θ Λ, Polar Z Y θ J Λ ∧ Amplitude Z ((X+C θ)^2*Y) 0 ∧
      (Amplitude Z Y 0 ∨ Amplitude Z ((X+C θ)^3*Y) 0) := by
  obtain ⟨B,hB,hu⟩ := order_factor g.monic.ne_zero z
  rw [e.order rfl] at hB
  obtain ⟨W,Z,Y,U,a,θ,hp,ht,hU,hb⟩ := g.read e hs hB hu
  let t := 4*z^2*a
  obtain ⟨V,hV,hv⟩ := second_drop e.nz hU hb
  have hs₂ := g.vanish e hs (second_fit (z := z) (a := t)) (i := 16)
    (by decide) (by decide) (by decide) (.inr hn)
  have hh := ht.read (i := 4) (by decide) hs₂ hV
  rw [hv,mul_assoc] at hh
  have h₂ := remove_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ e.nz)) hh
  refine ⟨_,_,_,_,hp,h₂,?_⟩
  by_cases he : β = 0
  · subst β
    right
    obtain ⟨S,hS,hv'⟩ := fourth_drop e.nz hU hb
    have hs₄ := g.vanish e hs (fourth_fit (z := z) (a := t)) (i := 18)
      (by decide) (by decide) (by decide) (.inr hn)
    have hh' := ht.read (i := 6) (by decide) hs₄ hS
    rw [hv',add_mul,mul_assoc,mul_assoc] at hh'
    have h₃ := hh'.sub (h₂.scale (16*α*z^12))
    rw [add_sub_cancel_right,mul_zero,sub_zero] at h₃
    exact remove_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ e.nz)) h₃
  left
  obtain ⟨S,hS,hv'⟩ := third_drop e.nz hU
  have hs₃ := g.vanish e hs (third_fit (z := z) (a := t)) (i := 17)
    (by decide) (by decide) (by decide) (.inr hn)
  have hh' := ht.read (i := 5) (by decide) hs₃ hS
  rw [hv'] at hh'
  exact remove_zero (mul_ne_zero (mul_ne_zero (by norm_num) he) (pow_ne_zero _ e.nz)) hh'

end Sheet

end J2.Orbit363
