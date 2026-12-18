module

public import J2.Orbit360.Distinguish
public import J2.DoubleSix.Probe

/-! # The even and odd interpolating weights for an integral split -/

@[expose] public section
noncomputable section
namespace J2.Orbit360
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v : K} {i j k l m n d N p q D c r s M : ℕ} {w : Weight} {L : ℤ}
variable {A B T : K[X]}


variable [CharZero K] [IsAlgClosed K]
open DoubleSix

def even (a t : K) : Plane K :=
  y K^2-MvPolynomial.C (a^2)-MvPolynomial.C (2*t)*(x K*y K)

def evenAt (a t : K) : Plane K :=
  y K*(x K*y K+2*MvPolynomial.C a)-MvPolynomial.C (2*t)*(x K*y K+MvPolynomial.C a)

omit [CharZero K] [IsAlgClosed K] in
theorem even_test (a t : K) : WeightTest (even a t) 2 :=
  (WeightTest.Y.sqr.sub (WeightTest.const _) (by decide) (by decide)).sub
    ((WeightTest.const _).mul (WeightTest.X.mul WeightTest.Y)) (by decide) (by decide)

omit [CharZero K] [IsAlgClosed K] in
theorem even_zoom (a t : K) :
    zoom 1 1 (center a (even a t)) = x K^1 * evenAt a t := by
  simp only [zoom,center,even,evenAt,map_sub,map_pow,map_mul,map_add,
    subst_x,subst_y,subst_C,pow_one]
  ring

omit [IsAlgClosed K] in
theorem even_root (hz : z ≠ 0) (t u : K) :
    (border (evenAt z t)).eval u = 0 ↔ u = t := by
  simp only [evenAt,map_mul,map_add,map_sub,border_x,border_y,border_C,
    eval_mul,eval_sub,eval_add,eval_C,eval_X,map_ofNat,eval_ofNat,eval_zero]
  rw [show u*(0*u+2*z)-2*t*(0*u+z) = 2*z*(u-t) by ring]
  simp [hz,sub_eq_zero]

theorem second_test (h : Mother 6 P Q f J z) (hp : Level (dir 1 1) P 54)
    (hq : Level (dir 1 1) Q 72) (t : Tie (center z P) (center z Q) 3 4 6 1 1)
    (hg : WeightTest G d) (he : zoom 1 1 (center z G) = x K^1 * R)
    (hi : d+72*2 < i+(2*54-1)) (hi' : 2*54+i ≡ (d+2*72)+1 [MOD 2])
    (hl : 2*54+i ≤ 72*2+8) (hn : i+2*(2*54) < 1024)
    (hj : j+(1+1*(4*6)*2) = 1*i+1*(2*(3*6)-1)) :
    AtIndex ((focus 1 1 (3*6) (center z P))^2)
      (R*(focus 1 1 (4*6) (center z Q))^2) 36 512 j 0 := by
  have hv := h.vanish hp hq hg (by decide) (by decide) hi hn hi' hl (by intro hh; contradiction)
  rw [map_mul,map_pow,map_pow] at hv
  rw [← t.first.focus_power]
  exact focus_value hv (by decide) t.ap t.bp (t.first.inward_power 2) t.second he hj (by decide)

theorem integral (h : Mother 6 P Q f J a) (hp : Level (dir 1 1) P 54)
    (hq : Level (dir 1 1) Q 72) (g : Chart (center a P) (center a Q) 3 4 18 7 6)
    (u : Tie (center a P) (center a Q) 3 4 6 1 1) (c : Cut 3 4 18 7 6 1 1 12 6)
    (s : Split (center a P) (center a Q) H 3 4 6 1 1)
    (hz : z ≠ t) (h₁ : (col H).rootMultiplicity z = 3)
    (h₂ : (col H).rootMultiplicity t = 3) : False := by
  obtain ⟨hm,hd,⟨α,hα,hA⟩,_⟩ := s.normalized u
  refine distinguish (P := focus 1 1 (3*6) (center a P)) (Q := focus 1 1 (4*6) (center a Q))
    (g.child u c s z h₁ (by decide)) (g.child u c s t h₂ (by decide)) hz hα hA hm hd
    ((GD.unit_order (s.col_ne u.bp) z).trans h₁)
    ((GD.unit_order (s.col_ne u.bp) t).trans h₂) ?_ ?_
  · intro t
    exact ⟨_,second_test (i := 42) h hp hq u (probe_test a t) (probe_zoom a t)
      (by decide) (by decide) (by decide) (by decide) rfl,probe_root h.nz t⟩
  intro t
  exact ⟨_,second_test (i := 43) h hp hq u (even_test a t) (even_zoom a t)
    (by decide) (by decide) (by decide) (by decide) rfl,even_root h.nz t⟩

end J2.Orbit360
