module

public import J2.Seven360.Double.Rolled

/-! # Finite residues in the translated table -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

namespace Double

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W Z : Plane K} {z a J r ε : K} {f M A B D E : K[X]}
    {b i j k l m n d : ℕ} {s : Finset K}

variable {w : K} {L' : ℕ → K[X]}


open Minors RationalMinors

structure PoleRows (a : K) (v : ℕ → K) : Prop where
  nonzero : a ≠ 0
  four : v 4 = a*v 1
  seven : v 7 = a*v 4
  ten : v 10 = a*v 7
  next : v 12-6*a*v 9+9*a^2*v 6-4*a^3*v 3 = 0

structure FiniteRows (D : K[X]) (s : Finset K) (W : ℕ → K[X]) : Prop where
  ne : D ≠ 0
  away : ∀ t : K, t ≠ 0 → t ∉ s → D.rootMultiplicity t = 0
  near : ∀ z ∈ s, ∃ (d : ℕ) (u a : K) (v : ℕ → K), u ≠ 0 ∧ At d (D.comp (X+C z)) u ∧
    PoleRows a v ∧ ∀ j ≤ 12, At d ((W j*nodes s^pole j).comp (X+C z)) (u*v j)

variable {u c : K} {v : ℕ → K}

omit [CharZero K] [IsAlgClosed K] in
theorem Values.edge (h : Values a L') (hε : ε ≠ 0) (hz : z ≠ 0)
    (hv : ∀ j ≤ 12, j%3 ≠ 2 → v j = c*z^(8+4*j)*(L' j).coeff (phase j)) :
    PoleRows (z^12*ε^2*a) (fun j => v j*ε^pole j) := by
  have h₁ := h.spread 1 (by decide) (by decide)
  have h₄ := h.spread 4 (by decide) (by decide)
  have h₇ := h.spread 7 (by decide) (by decide)
  norm_num at h₁ h₄ h₇
  refine ⟨mul_ne_zero (mul_ne_zero (pow_ne_zero _ hz) (pow_ne_zero _ hε)) h.nonzero,
    ?_,?_,?_,?_⟩
  · rw [hv 4 (by decide) (by decide),hv 1 (by decide) (by decide)]
    norm_num [phase,pole,h₁];ring
  · rw [hv 7 (by decide) (by decide),hv 4 (by decide) (by decide)]
    norm_num [phase,pole,h₄];ring
  · rw [hv 10 (by decide) (by decide),hv 7 (by decide) (by decide)]
    norm_num [phase,pole,h₇];ring
  rw [hv 12 (by decide) (by decide),hv 9 (by decide) (by decide),
    hv 6 (by decide) (by decide),hv 3 (by decide) (by decide)]
  norm_num [phase,pole]
  linear_combination c*z^56*ε^8*h.next

omit [CharZero K] [IsAlgClosed K] in
theorem at_node (hz : z ∈ s) (j : ℕ) :
    At j ((nodes s^j).comp (X+C z)) ((derivative (nodes s)).eval z^j) := by
  rw [nodes_derivative hz,nodes_split hz,mul_pow,mul_comp,pow_comp,sub_comp,X_comp,C_comp,
    add_sub_cancel_right]
  exact ⟨_,rfl,by simp⟩

theorem finite_rows (h : Horizontal P Q T 2 3 100 20)
    (p : Rows P Q 40 6 A L') (ha : A ≠ 0) (he : ∃ n, A = slice P 40^n)
    (hs : 0 ∉ s) (hs' : ∀ t ∈ s, (row T).rootMultiplicity t = 12)
    (ht : ∀ t : K, t ≠ 0 → t ∉ s → (row T).rootMultiplicity t = 0)
    (c : K) (q : K[X]) : FiniteRows (A*slice P 40) s (rolled c q L') := by
  have hn : slice P 40 ≠ 0 := h.top_orders.1
  refine ⟨mul_ne_zero ha hn,?_,?_⟩
  · intro t ht₀ hts
    obtain ⟨n,rfl⟩ := he
    have hh : (slice P 40).rootMultiplicity t = 2*(row T).rootMultiplicity t := h.top_orders.2.2 t
    rw [rootMultiplicity_mul (mul_ne_zero ha hn),order_pow hn,hh,ht t ht₀ hts]
    omega
  intro z hz
  obtain ⟨d,u,a,L,hd,hu,hD,g,hl⟩ := sample h (hs' _ hz) p ha
  choose! v hv hv' using fun (j : ℕ) (hj : j ≤ 12) =>
    leading_roll (j := j) (z := z) (u := u) (L' := L') (L₁ := L) (c := c) q hj hd hu hl
  have hzn : z ≠ 0 := fun he => hs (he ▸ hz)
  have h₀ := g.edge (nodes_simple hz) hzn hv'
  refine ⟨d,u,_,_,hu,hD,h₀,?_⟩
  intro j hj
  have hh := combine (hv j hj) (at_node hz (pole j))
  rw [Nat.sub_add_cancel (by unfold pole;omega : pole j ≤ d),← mul_comp,mul_assoc u] at hh
  exact hh

end Double

end J2.Seven360
