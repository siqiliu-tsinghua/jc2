module

public import J2.DoubleSeven.Sample

/-! # The two endpoints share the quartic test and the same source constant -/

@[expose] public section
noncomputable section
namespace J2.DoubleSeven
open Polynomial Poles
open Residue hiding line

variable {K : Type*} [Field K] {N A F G H : K[X]} {ε z d b a u w m J : K}
    {n R S α β γ t v l r : K} {P Q Z : Plane K}

open TwoTwentyEight

open Check (value)
variable {c p ν : K} {σ : ℕ → K}

theorem physical_angle (h : Centre Z N A c) (e : EndPoint z ε) (hn : N.eval z ≠ 0)
    (t : Calibrated P (MvPolynomial.C ε*center z Z) (ε*u) J d σ) :
    ∃ R S α β γ, Coords N A c z ε (N.eval z) d R S (1-N.eval (1-z)/N.eval z) α β γ ∧
      Angle (value σ 257) (value σ 101*value σ 197) R S := by
  obtain ⟨_,hn',he,hf⟩ := physical h e t
  rw [eval_add,eval_mul,eval_C] at he
  rw [eval_add,eval_mul,eval_pow,eval_mul,eval_mul,eval_ofNat,eval_C] at hf
  have hu : u ≠ 0 := by intro h; simp [h] at hn'; exact hn hn'
  have hd := t.dn
  let α := A.eval z/d
  let R := (A.eval z*N.eval z+c)/(N.eval z*d)
  let S := 2*R*α-α^2
  have ha : A.eval z = d*α := by unfold α; field_simp
  have hR : c = N.eval z*d*(R-α) := by unfold R α; field_simp; ring
  have hS : (A.eval z)^2*N.eval z+2*c*A.eval z = N.eval z*d^2*S := by
    rw [hR,ha]; unfold S; ring
  obtain ⟨h₁,h₂⟩ := slope_at h.base e hn
  refine ⟨R,S,α,ε*(derivative A).eval z/d,(derivative (derivative A)).eval z/d,
    ⟨rfl,h₁,h₂,ha,?_,?_,hR,rfl⟩,⟨σ,t.frame,t.same,rfl,rfl,?_,?_⟩⟩
  · field_simp
    linear_combination -(derivative A).eval z*e.sq
  · field_simp
  · have hl : A.eval z*N.eval z+c = N.eval z*d*R := by unfold R; field_simp
    rw [hl,hn'] at he
    apply mul_left_cancel₀ (mul_ne_zero hu (pow_ne_zero 6 hd))
    linear_combination he
  rw [hS,hn'] at hf
  apply mul_left_cancel₀ (mul_ne_zero hu (pow_ne_zero 7 hd))
  linear_combination hf

theorem observed (e : EndPoint z ε) (he : N.eval z = u*d^5*p)
    (hJ : ν*(ε*u)^5*d^17 = J)
    (r : Coords N A c z ε (N.eval z) d R S n α β γ) :
    ε*J*c^8*p^5 = (N.eval z)^13*ν*(R-α)^8 ∧
    N.eval z*testValue A z ε*(R-α) = c*(γ-6*β+12*α) := by
  constructor
  · rw [← hJ,r.offset,he]
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> ring
  rw [testValue,r.second,r.first,r.value,r.offset]
  linear_combination -6*N.eval z*d*β*(R-α)*e.sq

theorem Clearing.sample [CharZero K] (t : Clearing P Q Z) (h : Centre Z N A c)
    (e : EndPoint z ε) (hn : N.eval z ≠ 0)
    (s : Site (center z P) (center z Q) (MvPolynomial.C ε*center z Z) (ε*u) J) :
    Sample (N.eval (1-z)/N.eval z) (N.eval z) ε J c (testValue A z ε) := by
  obtain ⟨d,σ,w⟩ := s.normalize
  obtain ⟨R,S,α,β,γ,r,a⟩ := physical_angle h e hn w
  obtain ⟨hf,he,_⟩ := physical h e w
  obtain ⟨u',w',a',b',c',raw⟩ := t.raw e s
  have hv := h.read (c := c') e s r hf
  have hs := hv.system raw e.sq hn w.dn
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,a,r.rel,hs,observed e he w.constant r⟩

theorem Clearing.pair_of [CharZero K] [IsAlgClosed K] (t : Clearing P Q Z) (h : Centre Z N A c)
    {M : K[X]} (l : PairFace P Q M J) {D : K[X]} (d : Sextic M D) :
    ∃ y : K, Sample (N.eval 1/N.eval 0) (N.eval 0) (-1) J c y ∧
      Sample (N.eval 0/N.eval 1) (N.eval 1) 1 J c y := by
  have e : EndPoint (0:K) (-1) := .inl ⟨rfl,rfl⟩
  have e' : EndPoint (1:K) 1 := .inr ⟨rfl,rfl⟩
  have a := t.sample h e h.left (t.site_of l d e)
  have b := t.sample h e' h.right (t.site_of l d e')
  rw [sub_zero,quartic_test h.degree] at a
  rw [sub_self] at b
  exact ⟨_,a,b⟩

theorem Clearing.pair [CharZero K] [IsAlgClosed K] {R' : Plane K} (t : Clearing P Q Z) (h : Centre Z N A c)
    {M : K[X]} (l : Twin P Q R' M J) {D : K[X]} (d : Sextic M D) :
    ∃ y : K, Sample (N.eval 1/N.eval 0) (N.eval 0) (-1) J c y ∧
      Sample (N.eval 0/N.eval 1) (N.eval 1) 1 J c y :=
  t.pair_of h l.pairFace d

end J2.DoubleSeven
