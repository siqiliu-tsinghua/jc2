module

public import J2.Triple38.Split
public import J2.RatioMoment.Table

/-! # Two simultaneous ranges of tests at both triple poles -/

@[expose] public section
noncomputable section
namespace J2.Triple38
open Polynomial Residue Poles
open scoped Classical

open MomentOrder RatioMoment Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V H R : Plane K} {f : K[X]} {z J v : K} {i j w d : ℕ}

variable {p q n : ℕ}

structure Pair (P Q R : Plane K) (f : K[X]) (J z : K) : Prop extends
    Data 3 8 9 7 9 11 P Q R f J where
  root : f.rootMultiplicity z = 3
  masses : ∀ t, f.rootMultiplicity t ≤ 1 ∨ f.rootMultiplicity t = 3
  count : (group f 3).card ≤ 2

/-- Number of polynomial tests required before either possible first slope. -/
def allowance (p q n : ℕ) : Bool :=
  (List.range (n+1)).all fun i => (List.range 4).any fun w =>
    decide ((w = 0 ∨ 72*q*(p*27)+2*w*(p*27) < i*(p*27)+p*27*(p*27)) ∧
      8*i+23*(p*9-1) < 23*(w+q*24) ∧ 23*(p*9)+23*(w+q*24) ≤ 8*384 ∧
      3*i+8*(p*9-1)+2*(p*3-1) < 8*(w+q*24)+2*(q*8) ∧
      2*(p*3)+2*(q*8) ≤ 128 ∧ 8*(p*9)+(3*i+8*(p*9-1)+128) ≤ 3*384 ∧
      8*(p*9)+8*(w+q*24) ≤ 3*384)

namespace Pair

variable (h : Pair P Q R f J z)
include h

theorem window (hp : 0 < p) (q : ℕ) :
    Control (P^p) (Q^q) (p*27) (p*27) (72*q) :=
  RatioMoment.of_table h.table (by decide) (by decide) h.source (by decide)
    (E' := 270) rfl (F' := 720) rfl (by decide) hp q

omit [CharZero K] [IsAlgClosed K] in
theorem order (p : ℕ) {x : K} (hx : f.rootMultiplicity x = 3) :
    (border (P^p)).rootMultiplicity x = p*9 := by
  rw [map_pow,h.first,order_pow (pow_ne_zero _ h.monic.ne_zero),order_pow h.monic.ne_zero,hx]

theorem quiet (hp : 0 < p) (hn : n+2*(p*27) < 384) (hb : allowance p q n = true)
    (hc : (7:ℤ)*↑(p*3*1:ℕ) ≤ ↑(p*27:ℕ))
    (hi : (↑(p*27:ℕ)+n-↑(72*q:ℕ):ℤ)*↑(p*3*1:ℕ) < ↑(p*27:ℕ)) :
    ∀ i ≤ n, Quiet (P^p) (Q^q) 384 i := by
  have hw := h.window hp q
  have hm : 0 < p*9 := by omega
  intro i hi'
  refine hw.quiet (by omega) ?_
  intro j hj prev
  obtain ⟨w,_,hh⟩ := List.any_eq_true.mp (List.all_eq_true.mp hb j (List.mem_range.mpr (by omega)))
  obtain ⟨hw',h₁,h₂,h₃,h₄,h₅,h₆⟩ := of_decide_eq_true hh
  have hv : border (P^p) = f^(p*3) := by rw [map_pow,h.first,← pow_mul,mul_comm]
  refine sparse_ratio hv h.monic.ne_zero (by omega) ((h.source.power q).denominator hp)
    h.count h.masses hw' (by omega) hc
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)) hi) ?_
  intro t hz d v hwd hy
  obtain ⟨U,V,path,_,ht⟩ := resolve (h.toFace.chart hz (by decide))
  have ht' := before prev hw.pos hw.monic hw.degree (by decide) hm (h.order p hz)
  rw [map_pow,map_pow] at ht'
  rw [map_pow,map_pow,mul_assoc] at hy
  have tv := ht'.through hm path (H := y K^d) hy rfl
  rcases ht with t|⟨A,B,g⟩
  · exact delayed t hm hwd h₁ h₂ tv
  exact g.early hp hwd h₃ h₄ h₅ h₆ tv

theorem read (hp : 0 < p) (path : Shifts 3 8 7 3 (center z P) (center z Q) U V)
    (hq : ∀ j ≤ i, Quiet (P^p) (Q^q) 384 j) (w : ℕ) :
    Value (U^p) (y K^w*V^q) (p*9) 384 i 0 := by
  have hw := h.window hp q
  have hm : 0 < p*9 := by omega
  have hv := (hq i le_rfl).at_order hw.monic (h.order p h.root) hm w
  have hh := before (i := i) (fun j hj => hq j hj.le) hw.pos hw.monic hw.degree
    (by decide) hm (h.order p h.root)
  rw [map_pow,map_pow] at hh hv
  exact hh.through hm path hv rfl

end Pair

end J2.Triple38
