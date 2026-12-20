module

public import J2.FourHundred.FifteenTwoSplit
public import J2.FourHundred.FifteenTwoPositions
import J2.FourHundred.FifteenTwoPhase
import J2.Residue.FirstIndex
import J2.Residue.Prepare

/-! # Obstruction to the vanishing of the seventh moment on five points -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.FifteenTwo
open QuarticOrbit
open Polynomial Residue Poles Cluster
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q U V H G R S T B : Plane K} {f g L : K[X]} {a b z J v w u κ t : K}
  {i j l k m n p q d N : ℕ}
abbrev innerP (P : Plane K) := focus 5 4 (2*15) P
abbrev innerQ (Q : Plane K) := focus 5 4 (5*15) Q

omit [CharZero K] [IsAlgClosed K] in
theorem prepare_constant (h : QuarticOrbit.Layer P Q f 15 5 7) :
    ∃ w, AtIndex (P^2) Q 60 128 7 w := by
  obtain ⟨c,hc,hb⟩ := h.top
  have he : border (MvPolynomial.C c⁻¹*P^2) = f^4 := by
    rw [map_mul,border_C,hb,← mul_assoc,← map_mul,inv_mul_cancel₀ hc,map_one,one_mul]
  have hm : (border (MvPolynomial.C c⁻¹*P^2)).Monic := he.symm ▸ h.monic.pow 4
  have hd : (border (MvPolynomial.C c⁻¹*P^2)).natDegree = 60 := by
    rw [he,natDegree_pow,h.degree]
  obtain ⟨B,R,hR,_⟩ := prepared hm hd (N:=128) (by decide) (by decide) Q
  have e : AtIndex (MvPolynomial.C c⁻¹*P^2) Q 60 128 7 (entry R 7 59) :=
    ⟨_,_,hR,rfl⟩
  have u := e.scale hc 1
  rw [← mul_assoc,← map_mul,mul_inv_cancel₀ hc,map_one,one_mul,one_mul] at u
  exact ⟨_,u⟩

theorem Fourth.nonzero (h : Fourth P Q U V f L)
    (hv : AtIndex (innerP U^2) (y K*innerQ V) 60 128 7 0) : False := by
  obtain ⟨δ,hd,hf⟩ := h.shape
  obtain ⟨α,β,J,ha,hb,hJ,hp,hq,hj⟩ := h.form
  obtain ⟨_,ht⟩ := prepare_constant h.sheet
  obtain ⟨A,_,hA⟩ := h.sheet.sum (by decide) ht
  obtain ⟨W,hs,hW⟩ := h.sheet.sum (by decide) hv
  have read : ∀ z ∈ f.roots.toFinset, ∃ m : K, 25*(scale α β (slope δ z))^3*m^4 =
      -5*J/4 ∧ 11*W z = (11-5*(z*offset δ z))*m := by
    intro z hz
    have hr := (mem_roots h.sheet.monic.ne_zero).mp (Multiset.mem_toFinset.mp hz)
    have he := h.order hr
    have hw := hW z hr
    have hu := hA z hr
    rw [he] at hw hu
    exact at_root hd hf hr ha hb hJ hp hq hj (h.sheet.chart z he (by decide)) hu hw
  have hz : 0 ∈ f.roots.toFinset := (GD.root_mem h.sheet.monic.ne_zero).mpr
    (by rw [h.orbit.order_zero]; decide)
  obtain ⟨m,hm,he⟩ := read 0 hz
  have em : m = W 0 := by linear_combination -he/11
  subst m
  have hn : -5*J/4 ≠ 0 := by exact div_ne_zero (mul_ne_zero (by norm_num) hJ) (by norm_num)
  have hw : W 0 ≠ 0 := by intro e; apply hn; rw [← hm,e]; ring
  have hu : scale α β (slope δ 0) ≠ 0 := by intro e; apply hn; rw [← hm,e]; ring
  refine phase hz hw ?_ hs
  intro z hz' hne
  have hr := (mem_roots h.sheet.monic.ne_zero).mp (Multiset.mem_toFinset.mp hz')
  obtain ⟨m',hm',he'⟩ := read z hz'
  obtain ⟨ho,heq⟩ := outside (α:=α) (β:=β) hd ((roots hd hf hr).1.resolve_left hne)
  rw [ho] at hm'
  rw [heq] at he'
  exact compare hm hm' hu he'

end J2.FourHundred.FifteenTwo
