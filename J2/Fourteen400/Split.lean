module

public import J2.Fourteen400.Child
public import J2.Residue.FirstIndex
public import J2.Residue.WeightedChild
public import J2.Residue.Descend

/-! # The fourteenfold centre and its first three moments -/

@[expose] public section
noncomputable section
namespace J2.Fourteen400
open Polynomial Residue Poles Cluster GD

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V G S T : Plane K} {f g l A B W : K[X]} {u v z J a b : K} {i j k N m n : ℕ}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem choices : live 3 4 20 4 14 0 1 14 = [⟨13,10,18,27,4,[1]⟩] := by
  decide +kernel

structure Scene (P Q H : Plane K) (l : K[X]) : Prop where
  chart : Chart P Q 3 4 20 4 14
  tie : Tie P Q 3 4 14 13 10
  cut : Cut 3 4 20 4 14 13 10 18 27
  split : Split P Q H 3 4 14 13 10
  orbits : Orbits (unitLeading (col H)) l 10 4
  simple : Opposite.masses l = [1]

theorem scene (g : Chart P Q 3 4 20 4 14) :
    ∃ U V H : Plane K, ∃ l : K[X], Shifts 3 4 4 14 P Q U V ∧ Scene U V H l := by
  obtain ⟨U,V,a,b,d,e,path,h,t,u,ht|⟨hlt,H,w,hm⟩⟩ := g.resolve
  · exact absurd (h.gridEnd t u ht (grid_one _) (grid_one _)) (by decide +kernel)
  obtain ⟨L,ho,hL⟩ := Cluster.split h (transfer g.parent_index path.border_eq.1)
    (grid_one _) (grid_one _) t u hlt w hm
  rw [choices,List.mem_singleton,Choice.mk.injEq] at hL
  obtain ⟨rfl,rfl,rfl,rfl,hz,hs⟩ := hL
  rw [hz] at ho
  exact ⟨_,_,_,_,path,h,t,u,w,ho,hs⟩

omit [CharZero K] [IsAlgClosed K] in
private theorem on_grid {p : ℕ} (h : Bound (inward 13 10) P (-((↑(13:ℕ):ℤ)*p))) (a : K) :
    Grid (MvPolynomial.C a*focus 13 10 p P) 13 10 (-(13*p:ℤ)) := by
  have he := (grid_C a 13 10).mul ((grid_one P).zero_child (a := 13) (b := 10) h)
  simpa [centerFace,focus] using he

omit [CharZero K] [IsAlgClosed K] in
private theorem pass (t : Tie P Q 3 4 14 13 10)
    (hv : Value P (y K^j*Q) 42 1024 i v) (hj : j ≤ 2)
    (he : k+13*(j+15) = 10*i) (ha : a ≠ 0) (b : K) :
    AtIndex (MvPolynomial.C a*focus 13 10 42 P)
      (y K^j*(MvPolynomial.C b*focus 13 10 56 Q)) 42 256 k (b/a*v) := by
  have hv' : Value P (y K^j*Q^1) 42 1024 i v := by rwa [pow_one]
  have h := hv'.weighted_child (j := k) (M := 256) (by decide) t.ap t.bp t.first t.second
    (by omega) (by omega)
  rw [pow_one] at h
  rw [mul_left_comm]
  exact h.scale ha b

/-- The three moments start at indices at least 22, 23 and 25, and the
middle one has a nonzero coefficient at the indicated index. -/
theorem Scene.leading (g : Scene P Q H l)
    (hv : Value P (y K^j*Q) 42 1024 i v)
    (hi : i ≤ 21+2*j) (hj : j ≤ 2) (hl : i ≤ 24) :
    v = 0 ↔ ¬(i = 23 ∧ j = 1) := by
  have t := g.tie
  by_cases he : 10*i < 13*(j+15)
  · have hh := ((bound_y K (inward 13 10)).pow j).mul t.second
    have hz := hv.early (by decide) t.ap t.bp t.first (n := j+56)
      (hh.mono (by rw [inward_one];omega)) (by omega) (by omega)
    exact iff_of_true hz (by omega)
  obtain ⟨a,b,J,ha,hb,hf⟩ := normalized_child g.chart t g.cut g.split
  have ho := g.orbits
  obtain ⟨z,_,hz⟩ := Cluster.realize (g.split.col_ne t.bp) ho (show 1 ∈ Opposite.masses l from by rw [g.simple]; simp)
  have hs (x : K) (hx : x ≠ 0) : (unitLeading (col H)).rootMultiplicity x ≤ 1 := by
    rw [ho.order hx]
    by_contra! hy
    have hh := (Opposite.masses_mem l).mpr ⟨x^10,(root_mem ho.ne).mpr (by omega),rfl⟩
    rw [g.simple,List.mem_singleton] at hh
    omega
  have ht := angle hf ho.order_zero ((GD.unit_order (g.split.col_ne t.bp) z).trans hz)
    (on_grid t.first a)
  let k := 10*i-13*(j+15)
  have hk : k ≤ 22 := by unfold k;omega
  have hw := selected hf ho.order_zero hs hk (pass t hv hj (by unfold k;omega) ha b)
  by_cases h₁ : i = 23 ∧ j = 1
  · obtain ⟨rfl,rfl⟩ := h₁
    rw [iff_false_intro (by exact not_not.mpr (And.intro rfl rfl) : ¬¬(23 = 23 ∧ 1 = 1)),iff_false]
    intro hx
    rw [hx,mul_zero,pow_one] at hw
    exact signal hf ho.order_zero ht hw
  have hh := ((bound_y K (inward 11 3)).pow j).mul ht.second
  have hy := hw.early (by decide) ht.ap ht.bp ht.first (n := j+16)
    (hh.mono (by rw [inward_one];omega)) (by unfold k;omega) (by omega)
  exact iff_of_true ((mul_eq_zero.mp hy).resolve_left (div_ne_zero hb ha)) h₁

end J2.Fourteen400
