module

public import J2.ExtraOctuple.Data
public import J2.Eight360.Regular
public import J2.Transfer.Return

/-! # Horizontal data and the return to slope three -/

@[expose] public section
noncomputable section
namespace J2.Eight360
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {P Q H U V T : Plane K} {f g : K[X]} {J z w u a b : K}
    {h i j k l m n d : ℕ} {M L : ℕ → K[X]}

abbrev left (P : Plane K) := reindex (dir (-1) 3) 6 1 P
abbrev right (Q : Plane K) := reindex (dir (-1) 3) 9 1 Q
abbrev outerP (P : Plane K) := reindex (dir (-1) 4) 60 1 P
abbrev outerQ (Q : Plane K) := reindex (dir (-1) 4) 90 1 Q

structure Input (P Q : Plane K) : Prop where
  keller : Keller P Q
  first : Bound (axis 1) P 60
  infinity : Bound (dir 1 1) P 240
  infinity' : Bound (dir 1 1) Q 360
  upper : Bound (dir (-1) 3) P 6
  upper' : Bound (dir (-1) 3) Q 9
  top : slice P 60 ≠ 0
  degree : (slice P 60).natDegree = 180
  heavy : 174 ≤ (slice P 60).rootMultiplicity 0
  origin : ∃ c : K, c ≠ 0 ∧ border (atInfinity 240 P) = C c*X^60

theorem Input.light (t : Input P Q) {z : K} (hz : z ≠ 0) :
    (slice P 60).rootMultiplicity z ≤ 6 := by
  have he := Cover.two_orders t.top hz
  rw [t.degree] at he
  have := t.heavy
  omega

theorem input [CharZero K] (hc : Centered P Q 2 3 90 30 m) (hm : 87 ≤ m)
    (hp : Bound (mixed 3 1) P 6) (hq : Bound (mixed 3 1) Q 9) (ha : a ≠ 0) (hb : b ≠ 0) :
    Input (MvPolynomial.C a*P) (MvPolynomial.C b*Q) := by
  obtain ⟨T,ht⟩ := hc.toNormal.horizontal_data
  obtain ⟨hn,hd,ho⟩ := ht.top_orders
  have ht' : mixed 3 1 = dir (-1) 3 := by funext i; fin_cases i <;> simp
  rw [ht'] at hp hq
  have hl : (slice P 60).rootMultiplicity 0 = 2*m := (ho 0).trans (by rw [ht.order_zero hc])
  have hne : slice P 60 ≠ 0 := hn
  refine ⟨?_,(ht.minimal.horizontal ht.left).bound.C_mul a,
    (total_bound hc.data.left).C_mul a,(total_bound hc.data.right).C_mul b,
    hp.C_mul a,hq.C_mul b,?_,?_,?_,ExtraOctuple.mono ht.left hc.data.left ha⟩
  · obtain ⟨c,hc',hj⟩ := hc.minimal.keller
    exact ⟨a*(b*c),mul_ne_zero ha (mul_ne_zero hb hc'),
      by rw [jac_C_mul_left,jac_C_mul_right,hj,map_mul,map_mul]⟩
  · rw [slice_scale]; exact mul_ne_zero (C_ne_zero.mpr ha) hne
  · rw [slice_scale,natDegree_mul (C_ne_zero.mpr ha) hne,natDegree_C,zero_add]
    exact hd
  rw [slice_scale,rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr ha) hne),
    rootMultiplicity_C,zero_add,hl]
  omega

theorem Input.reverse (t : Input P Q) :
    ∃ a : K, a ≠ 0 ∧ localJac 240 360 (atInfinity 240 P) (atInfinity 360 Q) =
      MvPolynomial.C a*x K^598 := by
  obtain ⟨a,ha,hj⟩ := t.keller
  have hw : mixed 1 (-1) = dir 1 1 := by funext i; fin_cases i <;> simp
  have hp : Bound (mixed 1 (-1)) P 240 := hw.symm ▸ t.infinity
  have hq : Bound (mixed 1 (-1)) Q 360 := hw.symm ▸ t.infinity'
  have he := column_source hp hq hj
  rw [Int.cast_neg,Int.cast_one,neg_neg,one_mul,hw] at he
  exact ⟨a,ha,he⟩

theorem Input.box [CharZero K] [IsAlgClosed K] (t : Input P Q)
    (ht : Joint (atInfinity 240 P) (atInfinity 360 Q)) :
    ∃ p : K[X], p.eval 0 = 0 ∧
      Bound (axis 0) (translateY p (left P)) 6 ∧ Bound (axis 0) (translateY p (right Q)) 9 := by
  obtain ⟨a,_,hj⟩ := t.reverse
  have hw : mixed (↑(3:ℕ)) 1 = dir (-1) 3 := by funext i; fin_cases i <;> simp
  obtain ⟨p,hp,h₁,h₂⟩ := return_pair t.keller t.infinity t.infinity' t.first t.top
    (by rw [t.degree]) (by decide) (l := 3) (by decide) rfl (ht.regular hj)
    (R := 6) (S := 9) (by rw [hw]; exact t.upper) (by rw [hw]; exact t.upper')
  rw [hw] at h₁ h₂
  exact ⟨p,hp,h₁,h₂⟩

end J2.Eight360
