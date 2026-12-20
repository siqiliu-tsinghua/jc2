module

public import J2.ThreeNinetyEight.TwentyTwoRead

/-! # Separating the largest roots at the first available moment -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyEight.TwentyTwo
open Polynomial Residue Poles MomentOrder CommonRow Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W G : Plane K} {z w a b J v : K} {f L A B : K[X]} {i j k m n l p q d e r : ℕ}

open scoped Classical

structure Scene (P Q : Plane K) (f : K[X]) (J : K) (n : ℕ) : Prop extends
    Exterior 2 3 22 9 22 n 1 P Q f J where
  low : Level (dir 1 1) P 44
  high : Level (dir 1 1) Q 66
  sizes : Size f
  index_mem : n = 33 ∨ n = 77 ∨ n = 99

namespace Scene
variable (h : Scene P Q f J n)

include h in
omit [CharZero K] [IsAlgClosed K] in
theorem principal : (border P).Monic ∧ (border P).natDegree = 44 :=
  ⟨by rw [h.first]; exact h.monic.pow _,by rw [h.first,natDegree_pow,h.degree]⟩

include h in
omit [CharZero K] [IsAlgClosed K] in
theorem order (hz : f.rootMultiplicity z = k) : (border P).rootMultiplicity z = 2*k := by
  rw [h.first,order_pow h.monic.ne_zero,hz]

include h in
omit [CharZero K] in
theorem move (hz : f.rootMultiplicity z = k) (hk : 0 < k)
    (past : ∀ j < i, Quiet P Q 512 j)
    (path : Shifts 2 3 9 k (center z P) (center z Q) U V)
    (hv : Value (center z P) (y K^j*center z Q) (2*k) 512 i v) :
    Value U (y K^j*V) (2*k) 512 i v := by
  have hm := Nat.mul_pos (by decide : 0 < 2) hk
  have hp := RatioMoment.before past (by decide) (principal h).1 (principal h).2
    (by decide) hm (order h hz)
  rw [← pow_one (center z P),← pow_one (center z Q)] at hp hv
  simpa only [pow_one] using hp.through hm path hv (H := y K^j) rfl

include h
theorem quiet (hi : i ≤ 32)
    (hh : ∀ l ≤ i, (∀ m < l, Quiet P Q 512 m) → Sparse P Q 44 512 44 66 l) :
    Quiet P Q 512 i := by
  have hu := quiet_power_of (l := 1) (γ := 1) (E' := 0) (F' := 0) h.source (by decide)
    h.low h.high (principal h).1 (principal h).2 (by decide) (by decide) rfl rfl (by decide)
    (i := i) (N := 512) (by omega)
  simp only [pow_one,Nat.mul_one] at hu
  exact hu hh

theorem sparse_six {width : ℕ} (hi : i ≤ 32) (hw : width = 0 ∨ 22 + 2*width < i)
    (h₄ : ∀ z, f.rootMultiplicity z = 4 → n = 99 →
      ∀ j v, Value (center z P) (y K^j*center z Q) 8 512 i v → v = 0)
    (h₆ : ∀ z, f.rootMultiplicity z = 6 →
      ∀ j v, width ≤ j → Value (center z P) (y K^j*center z Q) 12 512 i v → v = 0) :
    Sparse P Q 44 512 44 66 i := by
  obtain ⟨S,hS,hs⟩ := h.sizes.six
  refine ⟨fun z => if z ∈ S then width else 0,2*width,Fives.counted _ _ hS _,by omega,?_⟩
  intro z hz j v hj hv
  dsimp only at hj
  rw [GD.root_mem (principal h).1.ne_zero,order h (z := z) rfl] at hz
  rw [order h (z := z) rfl] at hv
  rcases orders h.toExterior h.sizes h.index_mem (by omega : 0 < f.rootMultiplicity z) with
      he|⟨he,hi'⟩|he
  · rw [he] at hv
    exact MomentOrder.light (h.source.single.centered z) (by omega) (l := 4) (by decide)
      (by omega) (by decide) (by decide) hv
  · rw [he] at hv
    exact h₄ z he hi' _ _ hv
  rw [he] at hv
  rw [ite_eq_left (hs z he.ge)] at hj
  exact h₆ z he _ _ hj hv

omit [CharZero K] in
theorem read (hz : f.rootMultiplicity z = k) (hk : 0 < k)
    (path : Shifts 2 3 9 k (center z P) (center z Q) U V)
    (hq : ∀ l ≤ i, Quiet P Q 512 l) (j : ℕ) : Value U (y K^j*V) (2*k) 512 i 0 :=
  move h hz hk (fun _ hl => hq _ hl.le) path
    ((hq _ le_rfl).at_order (principal h).1 (order h hz) (Nat.mul_pos (by decide) hk) j)

end Scene
variable (h : Scene P Q f J 99)
include h

theorem quiet25 (hi : i ≤ 25) : Quiet P Q 512 i := by
  apply h.quiet (by omega)
  intro l hl past
  apply h.sparse_six (by omega) (width := l-24) (by omega)
  · intro z hz _ j v hv
    obtain ⟨U,V,H,w,g,hw⟩ := four h.toExterior h.sizes hz
    exact early_four g hw (by omega) (by omega) (h.move hz (by decide) past g.path hv)
  intro z hz j v hj hv
  obtain ⟨U,V,H,w,g,hw⟩ := six h.toExterior h.sizes hz
  exact early_six g hw (by omega) (by omega) (h.move hz (by decide) past g.path hv)

theorem no_six (hz : f.rootMultiplicity z = 6) : False := by
  obtain ⟨U,V,H,w,g,hw⟩ := six h.toExterior h.sizes hz
  exact late_six g hw (h.read hz (by decide) g.path (fun _ hi => quiet25 h hi) 0)

theorem quiet28 (hi : i ≤ 28) : Quiet P Q 512 i := by
  apply h.quiet (by omega)
  intro l hl past
  refine sparse_heavy h.first h.monic.ne_zero (by decide) h.source.single
    (k := 4) (a := 2) (l := 5) (w := l-27) ?_ ?_ (by omega) (by omega) (by decide) (by omega) ?_
  · have hu := group_bound f 4
    rw [h.degree] at hu
    omega
  · intro z
    by_cases ht : 0 < f.rootMultiplicity z
    · rcases orders h.toExterior h.sizes h.index_mem ht with he|⟨he,_⟩|he
      · exact .inl he.le
      · exact .inr he
      exact (no_six h he).elim
    omega
  intro z hz j v hj hv
  obtain ⟨U,V,H,w,g,hw⟩ := four h.toExterior h.sizes hz
  exact early_four g hw (by omega) (by omega) (h.move hz (by decide) past g.path hv)

theorem no_four (hz : f.rootMultiplicity z = 4) : False := by
  obtain ⟨U,V,H,w,g,hw⟩ := four h.toExterior h.sizes hz
  exact late_four g hw (h.read hz (by decide) g.path (fun _ hi => quiet28 h hi) 0)

end J2.ThreeNinetyEight.TwentyTwo
