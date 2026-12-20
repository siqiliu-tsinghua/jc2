module

public import J2.EightCycles.Stage
public import J2.OneThirtyTwo.Orbit
public import J2.Residue.Linear
public import J2.Residue.SwitchedDelay

/-! # The first switched residue of eight cubic orbits at ratio three to four -/

@[expose] public section
noncomputable section
namespace J2.TwentyFour396
open Polynomial Residue Poles Cluster Opposite GD EightCycles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V H G R S T : Plane K} {f L A B : K[X]} {z w a b c J v : K} {i j k n m l N : ℕ}

open scoped Classical

theorem square (h : Chart (center z P) (center z Q) 3 4 3 5 1)
    (hn : f ≠ 0) (hz : f.rootMultiplicity z = 1) (ha : a ≠ 0) (hb : b ≠ 0)
    (hp : border P = C a*f^3) (hq : border Q = C b*f^4)
    (hj : localJac 9 12 P Q = MvPolynomial.C J*x K^16)
    (hv : Value (center z Q) (center z (P^2)) 4 128 8 v) :
    v^2*(eval z (derivative f))^3 = a^3*J/(3*b^3) := by
  obtain ⟨g,hg,hgn⟩ := order_factor hn z
  rw [hz,pow_one] at hg
  rw [hg] at hp hq
  have h₃ := (OneThirtyTwo.first_term ha hgn hp).2
  have h₄ := (OneThirtyTwo.first_term hb hgn hq).2
  have he : localJac 9 12 (center z P) (center z Q) = MvPolynomial.C J*x K^16 := by
    rw [center,localJac_subst_y,hj]
    simp [y]
  rw [map_pow] at hv
  have hs := OneThirtyTwo.terminal h he (v := v) (by
    simpa only [map_one,one_mul] using hv.pad 1 36)
  rw [h₃,h₄] at hs
  have hd : eval z (derivative f) = g.eval z := by rw [hg]; simp
  rw [hd,eq_div_iff (mul_ne_zero (by norm_num : (3:K) ≠ 0) (pow_ne_zero _ hb))]
  apply mul_left_cancel₀ (pow_ne_zero 9 hgn)
  linear_combination hs

theorem critical (h : Chart P Q 3 4 9 2 24) (t : Tie P Q 3 4 24 1 3)
    (u : Cut 3 4 9 2 24 1 3 3 5) (g : Split P Q H 3 4 24 1 3)
    (ho : Orbits (unitLeading (col H)) L 3 0) (hl : masses L = [1,1,1,1,1,1,1,1])
    (hv : Value Q (P^2) 96 1024 i v) (hi : i ≤ 19) : v = 0 ↔ i < 19 := by
  by_cases hh : i ≤ 16
  · have hp : Bound (inward 1 3) (P^2) (-((1:ℤ)*↑(144:ℕ))) := by
      convert t.first.pow 2 using 1
      norm_num
    exact iff_of_true (hv.early (by decide) t.ap t.bp t.second hp
      (by omega) (by decide)) (by omega)
  have hh' := hv.next_power (by decide) t.ap t.bp t.first t.second (j := 3*i-49)
    (M := 128) (by omega) (by decide)
  obtain ⟨hm,hd,⟨α,ha,hp⟩,⟨β,hb,hq⟩⟩ := g.normalized t
  obtain ⟨w,hs,hw⟩ := hh'.root_sum (r := 4) (m := 24) hq hb hm hd (by decide) (by decide)
    (by omega)
  let F := unitLeading (col H)
  have hw' (z : K) (hz : z ∈ F.roots.toFinset) :
      Value (center z (focus 1 3 96 Q)) (center z ((focus 1 3 72 P)^2)) 4 128 (3*i-49) (w z) := by
    have hv' := hw z ((mem_roots hm.ne_zero).mp (Multiset.mem_toFinset.mp hz))
    rw [(unit_order ho hl hz).2] at hv'
    exact hv'
  have hc (z : K) (hz : z ∈ F.roots.toFinset) :=
    h.child t u g z ((GD.unit_order (g.col_ne t.bp) z).symm.trans
      (unit_order ho hl hz).2) (by decide)
  constructor
  · intro he
    by_contra! hi'
    have : i = 19 := by omega
    subst i
    rw [he] at hs
    obtain ⟨J,hJ,hj⟩ := Cluster.source h t u
    obtain ⟨S,hS,_⟩ := h.clock t u g
    have cp := t.first.focus_character (u := 2) t.bp (by decide) (by decide)
    have cq := t.second.focus_character (u := 2) t.bp (by decide) (by decide)
    have hn : 3*β^3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hb)
    refine EightCycles.impossible (GD.unit_clock hS) ho hm hl
      (show α^3*J/(3*β^3) ≠ 0 from
        div_ne_zero (mul_ne_zero (pow_ne_zero _ ha) hJ) hn) hs ?_ ?_
    · intro z hz y hy hy'
      exact Cover.agree cq (cp.pow 2) (by decide) (by decide : 2*2 ≡ 1 [MOD 3])
        (by decide) (by decide) (by decide) (unit_order ho hl hz).1 hy' (hw' z hz) (hw' y hy)
    intro z hz
    exact square (hc z hz) hm.ne_zero (unit_order ho hl hz).2 ha hb hp hq hj (hw' z hz)
  intro hi'
  rw [← hs]
  apply Finset.sum_eq_zero
  intro z hz
  have hv' := hw' z hz
  rw [map_pow] at hv'
  exact (hc z hz).switched_early (p := 2) (G := 1) (by decide +kernel)
    (by decide : Nat.Coprime 8 3) (by decide) (by rw [one_mul]; exact hv')
    (by omega) (by decide)

end J2.TwentyFour396
