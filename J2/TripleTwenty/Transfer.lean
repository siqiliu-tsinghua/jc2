module

public import J2.TripleTwenty.Read
public import J2.Residue.LinearWeight
public import J2.Residue.FirstIndex
public import J2.Residue.Select

/-! # Transport of the weighted residues through the half-integral split -/

@[expose] public section
noncomputable section
namespace J2.TripleTwenty
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R : Plane K}
    {a b c u v z t J l x₁ x₂ x₃ : K} {f L S : K[X]}
variable {i j d : ℕ}

def test (z : K) (d : ℕ) := (X-C z)^d

theorem centered (P : Plane K) (z : K) (d : ℕ) :
    center z (vertical (test z d)*P) = y K^d*center z P := by
  simp [test,center]

theorem move (h : Value P (y K^d*Q) 60 100 i v)
    (t : Tie P Q 3 4 20 1 2) (he : j+80+d = 2*i+59) (hd : d ≤ 5) (ha : a ≠ 0) (b : K) :
    AtIndex (MvPolynomial.C a*focus 1 2 60 P) (y K^d*(MvPolynomial.C b*focus 1 2 80 Q))
      60 40 j (b/a*v) := by
  have hy := (bound_y K (inward 1 2)).pow d
  have hq : Bound (inward 1 2) Q (-80) := t.second
  have hz : Bound (inward 1 2) (y K^d*Q) (-((1:ℤ)*↑(80+d:ℕ))) :=
    (hy.mul hq).mono (by rw [inward_one]; omega)
  have hx := h.next (by decide) t.ap t.bp t.first hz (j := j) (M := 40)
    (by omega) (by omega)
  have hu : reindex (inward 1 2) (-((1:ℤ)*↑(80+d:ℕ))) 1 (y K^d*Q) =
      y K^d*focus 1 2 80 Q := by
    rw [show -((1:ℤ)*↑(80+d:ℕ)) = d*inward 1 2 1+ -80 by rw [inward_one]; omega,
      hy.reindex_mul hq,reindex_ypow]
    rfl
  erw [hu] at hx
  rw [mul_left_comm]
  exact hx.scale ha _

variable [CharZero K] [IsAlgClosed K]

structure Input (P Q R : Plane K) (f : K[X]) (J z : K) : Prop
    extends Data 3 4 12 2 24 4 P Q R f J where
  site : f.rootMultiplicity z = 20

namespace Input

variable (g : Input P Q R f J z)
include g

theorem local_value (hi : i ≤ 14)
    (h : AtIndex P (vertical (test z d)*Q) 72 100 i v) :
    Value (center z P) (y K^d*center z Q) 60 100 i v := by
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

theorem early (t : Tie (center z P) (center z Q) 3 4 20 1 2)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (h : Model (MvPolynomial.C a*focus 1 2 60 (center z P))
      (MvPolynomial.C b*focus 1 2 80 (center z Q)) L S l)
    (hd : d < 2) (hi : i*72+36*72 ≤ 48*72+(d+1)*36)
    (hw : AtIndex P (vertical (test z d)*Q) 72 100 i v) : v = 0 := by
  have hv := g.local_value (by omega) hw
  rcases lt_or_ge (2*i+59) (80+d) with hl|hl
  · have hy := (bound_y K (inward 1 2)).pow d
    have hq : Bound (inward 1 2) (y K^d*center z Q) (-((1:ℤ)*↑(80+d:ℕ))) :=
      (hy.mul t.second).mono (by rw [inward_one]; norm_num)
    exact hv.early (by decide) t.ap t.bp t.first hq (by omega) (by omega)
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hl
  have hh := move hv t (j := j) (by omega) (by omega) ha b
  have he := TripleSixteen.early h.toFace h.small (by decide) (by omega) hh
  exact (mul_eq_zero.mp he).resolve_left (div_ne_zero hb ha)

end Input

end J2.TripleTwenty
