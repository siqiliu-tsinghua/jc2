module

public import J2.ThreeEightyFour.TwelveTrace
import J2.GD.Flux.Transport
import J2.Residue.Shifts
import J2.Twin.Rows

/-! # Testing a moving root with a polynomial weight -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Twelve
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G : Plane K} {z w a b J v : K} {f L : K[X]} {i j n : ℕ}

variable {R A : K[X]} {d : ℕ}

def testWeight (A L : K[X]) (d : ℕ) :=
  vertical A*(1+x K^2*vertical L)^d

omit [IsAlgClosed K] [CharZero K] in
theorem weight_border (A L : K[X]) (d : ℕ) : border (testWeight A L d) = A := by
  simp [testWeight]

omit [IsAlgClosed K] [CharZero K] in
theorem fixed (A : K[X]) (z : K) :
    mirror (zoom 1 1 (center z (vertical A))) = zoom 1 1 (center z (vertical A)) := by
  induction A using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add,hp,hq]
  | monomial i c =>
    simp [← C_mul_X_pow_eq_monomial,center,zoom,mirror]

omit [IsAlgClosed K] [CharZero K] in
theorem weight_fixed (A L : K[X]) (d : ℕ) (z : K) :
    mirror (zoom 1 1 (center z (testWeight A L d))) = zoom 1 1 (center z (testWeight A L d)) := by
  have hx : mirror (zoom 1 1 (center z (x K))) = -zoom 1 1 (center z (x K)) := by
    simp [mirror,center,zoom]
  simp only [testWeight,map_mul,map_pow,map_add,map_one,fixed,hx,neg_sq]

omit [IsAlgClosed K] [CharZero K] in
theorem weight_motion (A L : K[X]) (d : ℕ) (z a : K) (hn : n%2 = 1) :
    let G := zoom 1 1 (moved (testWeight A L d) z n a)
    x K^n ∣ G-mirror G ∧ border G = C (A.eval z) ∧
      coeffX (G-mirror G) n = C (2*(a*(derivative A).eval z)) := by
  obtain ⟨W,hw,hb⟩ := slide (center z (testWeight A L d)) (n := n) (by omega) a
  have ht : border (zoom 1 1 W) = C (a*(derivative A).eval z) := by
    rw [zoom_border (by decide) (by decide),hb,border_center,weight_border,derivative_comp,
      derivative_X_add_C,one_mul,eval_mul,eval_C,eval_comp,eval_add,eval_X,eval_C,zero_add]
  have hh : zoom 1 1 (moved (testWeight A L d) z n a) =
      zoom 1 1 (center z (testWeight A L d))+x K^n*zoom 1 1 W := by
    rw [moved,hw,map_add,map_mul,map_pow,show zoom 1 1 (x K) = x K by simp [zoom]]
  have he : zoom 1 1 (moved (testWeight A L d) z n a)-mirror (zoom 1 1 (moved (testWeight A L d) z n a)) =
      x K^n*(zoom 1 1 W+mirror (zoom 1 1 W)) := by
    rw [hh,map_add,map_mul,map_pow,weight_fixed,show mirror (x K) = -x K by simp [mirror],
      (show Odd n from Nat.odd_iff.mpr hn).neg_pow]
    ring
  refine ⟨⟨_,he⟩,?_,?_⟩
  · rw [hh,map_add,map_mul,map_pow,border_x,zero_pow (by omega : n ≠ 0),zero_mul,add_zero,
      zoom_border (by decide) (by decide),border_center,weight_border,eval_comp,eval_add,
      eval_X,eval_C,zero_add]
  rw [he,coeffX_of_pad,map_add,mirror_border,ht,C_comp,two_mul,map_add]

theorem Column.contribution (h : Column P Q f J) (hz : z ∈ group f 3)
    (hn : n%2 = 1) (hi : n ≤ 7) (ho : OddGap P n) (hr : Flow n f (coeffX P n) R) :
    ∃ u : K, u ≠ 0 ∧ ∀ (A L : K[X]) (d : ℕ) (w : K),
      Value (center z P) (center z (testWeight A L d*Q)) 6 128 (4+n) w →
      w = -u*(derivative (A*R)).eval z := by
  obtain ⟨u,hu⟩ := h.moves hz hn ho hr
  refine ⟨u,hu.nz,?_⟩
  intro A L d w hw
  have ht := hw.shift (by decide) (by omega : 0 < n) (-R.eval z)
  rw [map_mul,map_mul] at ht
  obtain ⟨hg,hb,ha⟩ := weight_motion A L d z (-R.eval z) hn
  have hh := hu.read hn hi hg hb ha ht
  rw [hh,derivative_mul,eval_add,eval_mul,eval_mul]
  have : (6-n:K) ≠ 0 := six_unit hn
  field_simp
  ring

end J2.ThreeEightyFour.Twelve
