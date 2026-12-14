module

public import J2.DoubleSix.Weights
public import J2.DoubleSix.Split

/-! # A quadratic test for the half-integral split -/

@[expose] public section
noncomputable section
namespace J2.DoubleSix
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v : K} {i j k l m n d N p q D c r s M : ℕ} {w : Weight} {L : ℤ}
variable {A B T : K[X]}

def quad (z a b : K) : Plane K :=
  (y K-MvPolynomial.C a*x K)^2-MvPolynomial.C z^2-MvPolynomial.C (2*z*b)*x K^2

theorem quad_test (z a b : K) : WeightTest (quad z a b) 2 := by
  unfold quad
  rw [sq (MvPolynomial.C z)]
  have hl : WeightTest (y K-MvPolynomial.C a*x K) 1 :=
    WeightTest.Y.sub ((WeightTest.const a).mul WeightTest.X) (by decide) (by decide)
  exact (hl.sqr.sub ((WeightTest.const z).mul (WeightTest.const z))
    (by decide) (by decide)).sub ((WeightTest.const _).mul WeightTest.X.sqr)
      (by decide) (by decide)

theorem shifted (z a b : K) :
    Residue.slide a b (center z (quad z a b)) =
      MvPolynomial.C (2*z)*y K+(y K+x K^2*MvPolynomial.C b)^2 := by
  simp only [quad,center,Residue.slide,subst_y,subst_C,subst_x,map_add,map_mul,map_pow,
    map_sub,map_ofNat]
  ring

theorem quad_lead (z a b : K) :
    let G := Residue.slide a b (center z (quad z a b))
    Bound (inward 5 2) G (-((↑(5:ℕ):ℤ)*↑(1:ℕ))) ∧
      border (focus 5 2 1 G) = C (2*z)*X := by
  have hp : Bound (inward 5 2) (y K+x K^2*MvPolynomial.C b) (-4) := by
    rw [mul_comm (x K^2)]
    exact ((bound_y K _).mono (by decide)).add (((bound_x K _).pow 2).C_mul _)
  have hq : Bound (inward 5 2) (MvPolynomial.C (2*z)*y K) (-5) := (bound_y K _).C_mul _
  have hh := hp.pow 2
  dsimp only
  rw [shifted]
  have hb := hq.add (hh.mono (by decide))
  refine ⟨hb,?_⟩
  erw [focus,hb.border_reindex,map_add,hh.face_zero (by decide),add_zero,
    face_C_mul,map_mul,col_C]
  exact congrArg (C (2*z)*·) (face_y K (inward 5 2))

variable [CharZero K] [IsAlgClosed K]

theorem Half.impossible (h : Half (Residue.slide a b (center z P))
    (Residue.slide a b (center z Q)) H t) (g : Mother P Q f J z)
    (hp : Level (dir 1 1) P 36) (hq : Level (dir 1 1) Q 54) : False := by
  have hv := g.vanish hp hq (quad_test z a b) (p := 1) (i := 23) (by decide)
    (by decide) (by decide) (by decide)
  have hw := hv.slide (by decide) a b
  rw [map_mul,map_pow,map_mul,map_pow] at hw
  have u := h.tie
  obtain ⟨hg,he⟩ := quad_lead z a b
  obtain ⟨hx,hc⟩ := hw.next_weight (by decide) u.ap u.bp u.first u.second hg
    (j := 6) (M := 100) (u := 1) (F := 1) rfl (by decide)
  obtain ⟨hm,hd,⟨α,hα,hA⟩,_⟩ := h.split.normalized u
  obtain ⟨r,s,hr,hs,ht⟩ := pair hx (by decide) hα hA hm hd (neg_ne_self.mpr h.nz).symm
    ((GD.unit_order (h.split.col_ne u.bp) _).trans h.one)
    ((GD.unit_order (h.split.col_ne u.bp) _).trans h.two)
  have heq := Cover.agree (u.first.focus_character u.bp (by decide : 2 ∣ 5+1) (by decide))
    (hc (by decide) (by decide)) (by decide) (a := 1) (by decide) (by decide)
    (by decide) (by decide) h.nz (neg_sq t) hr hs
  have hz := (half (h.chart.child u h.cut h.split t h.one (by decide)) hr).mp
    (by linear_combination (ht+heq)/2)
  rw [he,eval_mul,eval_C,eval_X] at hz
  exact mul_ne_zero (mul_ne_zero (by norm_num) g.nz) h.nz hz

end J2.DoubleSix
