module

public import J2.TwentyEight352.Read
public import J2.RatioMoment.Zoom
public import J2.Residue.Select

/-! # The ninth row at the twenty-eightfold root -/

@[expose] public section
noncomputable section
namespace J2.TwentyEight352
open Polynomial Residue Poles GD GD.Triples
open scoped Classical

open Cluster

variable {K : Type*} [Field K] {P Q H U V R : Plane K}
    {a b u v z t J l x₁ x₂ : K} {f L S : K[X]}
variable {i j d : ℕ}

def test (z : K) (d : ℕ) := (X-C z)^d

theorem centered (P : Plane K) (z : K) (d : ℕ) :
    center z (vertical (test z d)*P) = y K^d*center z P := by
  simp [test,center]

theorem step (t : Tie P Q 3 4 28 1 4) (ha : a ≠ 0) (hb : b ≠ 0) :
    RatioMoment.Step 4 84 112 P Q
      (MvPolynomial.C a*focus 1 4 84 P) (MvPolynomial.C b*focus 1 4 112 Q) :=
  ⟨t.bp,by decide,t.first,t.second,a,b,ha,hb,rfl,rfl⟩

variable [CharZero K] [IsAlgClosed K]

structure Input (P Q R : Plane K) (f : K[X]) (J z : K) : Prop
    extends Data 3 4 8 1 32 3 P Q R f J where
  site : f.rootMultiplicity z = 28

namespace Input

variable (g : Input P Q R f J z)
include g

theorem local_value (hi : i ≤ 9)
    (h : AtIndex P (vertical (test z d)*Q) 96 100 i v) :
    Value (center z P) (y K^d*center z Q) 84 100 i v := by
  obtain ⟨B,T,hb,hv⟩ := h
  have hw := hb.border_of_degree (by decide) g.table.monic.border_monic
    g.table.monic.border_degree (one_ne_zero (α := K)) (by simp)
  have he (w : K) : (border B).rootMultiplicity w = 3*f.rootMultiplicity w := by
    rw [hw,g.first,order_pow g.monic.ne_zero]
  rw [← centered,← hv]
  refine hb.select_power (by rw [he,g.site]) (by decide) (by decide) (by omega)
    (g.source.multiple _) ?_
  intro w hw _
  have hl := Cover.two_orders g.monic.ne_zero hw
  rw [g.site,g.degree] at hl
  rw [he]
  have hp : f.rootMultiplicity w ≤ 4 := by omega
  constructor
  · omega
  push_cast
  nlinarith

theorem early (t : Tie (center z P) (center z Q) 3 4 28 1 4)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (h : Model (MvPolynomial.C a*focus 1 4 84 (center z P))
      (MvPolynomial.C b*focus 1 4 112 (center z Q)) L S l)
    (hd : d < 2) (hi : i*96+24*96 ≤ 32*96+(d+1)*24)
    (hw : AtIndex P (vertical (test z d)*Q) 96 100 i v) : v = 0 := by
  have hv := g.local_value (by omega) hw
  rcases lt_or_ge (4*i+83) (112+d) with hl|hl
  · have hy := (bound_y K (inward 1 4)).pow d
    have hq : Bound (inward 1 4) (y K^d*center z Q) (-((1:ℤ)*↑(112+d:ℕ))) :=
      (hy.mul t.second).mono (by rw [inward_one]; norm_num)
    exact hv.early (by decide) t.ap t.bp t.first hq (by omega) (by omega)
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hl
  obtain ⟨_,hc,hh⟩ := (step t ha hb).descend hv (j := j) (M := 40) (by omega) (by omega)
  have he := TripleSixteen.early h.toFace h.small (by decide) (by omega) hh
  exact (mul_eq_zero.mp he).resolve_left hc

end Input

end J2.TwentyEight352
