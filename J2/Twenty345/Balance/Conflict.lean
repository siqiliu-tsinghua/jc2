module

public import J2.Twenty345.Balance.Second
public import J2.Twenty345.Circular.End
public import J2.Twenty345.Symmetry.Apply

/-! # The common two-sided degree 345 configuration is impossible -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Reverse
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

open Poles Minors Residue
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R B U V : Plane K} {J z w : K} {f A D : K[X]} {T : ℕ → Plane K}
    {i j n k d N : ℕ} {M : ℕ → K[X]} {I H : Fin 3 → ℕ} {c : ℤ}
variable {o : Bud K} {G H' S : Plane K} {v t : K}
open MvPolynomial renaming C → mc
variable {a b u p q r : K} {F W L : K[X]} {α : K → K}
variable {g : Window P Q R f J 3} {l : K}

namespace Panel
variable (h : Panel g o t b p q l)
include h

theorem symmetric_form (hr : Record P Q f J α) (hu : q = u*p) :
    (nodes (group f 3)).comp (X+C (o.s+u)) = Symmetry.F u (-2*t) (t^2-b) (-p) := by
  rw [h.polynomial hr hu,quint,quart,map_sub,map_mul,map_sub,borderZ,border_C,
    map_sub,map_pow,borderV,border_C,border_C]
  simp only [sub_comp,mul_comp,X_comp,C_comp,pow_comp,Symmetry.F,
    map_pow,map_mul,map_neg,map_ofNat,map_sub,map_add]
  ring

theorem impossible (hr : Record P Q f J α) : False := by
  choose T ht using MomentOrder.moment_table g.table (by decide) (by decide)
  obtain ⟨s,m,j,A,W,v,hh,_,ha⟩ := g.toInput.link_spots hr.points ht
  let u := q/p
  have hu : q = u*p := (div_mul_cancel₀ q (h.pn hr)).symm
  obtain ⟨k,hk⟩ := h.factor_A hr hu hh.linearA ha
  obtain ⟨c,hc⟩ := h.factor_U hr hu hh ha
  have hf := h.symmetric_form hr hu
  obtain ⟨hu₀,h₁,h₂,y,d,hl,hg⟩ := Symmetry.apply_link hh hf hk hc
  rw [hu₀,add_zero] at hk
  rw [hu₀,add_zero,h₁,h₂] at hf
  have hf' : (nodes (group f 3)).comp (X+C o.s) = X^5+C (-p) := by
    rw [hf,Symmetry.F];simp;ring
  obtain ⟨he,he'⟩ := h.pure hr hu
  exact Circular.exclude hh h.toFrame hr he he' (neg_ne_zero.mpr (h.pn hr))
    hf' hl hg hk ha (by rw [neg_neg];exact h.sample hr hu)

end Panel

theorem impossible (h : Input P Q R f J) : False := by
  obtain ⟨_,_,_,g,o,t,hf⟩ := frame h
  obtain ⟨α,hr⟩ := record g.toInput hf.quiet
  obtain ⟨b,p,q,l,hp⟩ := hf.panel
  exact hp.impossible hr

end J2.Twenty345.Reverse
