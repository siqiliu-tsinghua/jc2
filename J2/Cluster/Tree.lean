module

public import J2.Cluster.Choices

/-!
# Every genuine split passes the recursive test

The recursion follows the zero child and every heavy orbit at once.
Pure translations preserve both the grid and the orders of the old column.
-/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.Cluster
open Opposite Sieve GD

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K}
  {r s D c k n a b d e A B fuel : ℕ} {t τ : ℤ}

theorem kids (h : Chart P Q r s D c k) (hn : Parent P r D n)
    (hp : Grid P A B t) (hq : Grid Q A B τ)
    (w : Tie P Q r s k a b) (u : Cut r s D c k a b d e) (hlt : e < (r+s)*d)
    (hH : Split P Q H r s k a b) (hm : ∀ z : K, (col H).rootMultiplicity z ≠ k)
    (ih : ∀ {U V : Plane K} {i X Y j : ℕ} {t' τ' : ℤ},
      Chart U V r s d e j → Parent U r d i → Grid U X Y t' → Grid V X Y τ' → j < k →
      tree r s fuel d e i X Y j = true) :
    ∃ L : Polynomial K, Orbits (unitLeading (col H)) L b ((col H).rootMultiplicity 0) ∧
      let p : Choice := ⟨a,b,d,e,(col H).rootMultiplicity 0,masses L⟩
      p ∈ choices r s D c k n ∧
      p.proceed A B (tree r s fuel d e p.index) = true := by
  obtain ⟨S,hc,_⟩ := h.clock w u hH
  obtain ⟨_,_,step,_,_⟩ := h.descend w u hlt hH hm
  have hs : Supported b k (col H) := fun _ => hH.column_class w.coprime
  obtain ⟨L,ho⟩ := hs.unit.orbits w.bp (unit_monic hc.nz).ne_zero
  rw [unit_order hc.nz] at ho
  have hd := (unit_degree hc.nz).trans (hH.degree w.bp)
  have ht : k = (col H).rootMultiplicity 0 + b*(masses L).sum := by
    rw [masses_total]; exact hd.symm.trans ho.total
  have small (z : K) : (col H).rootMultiplicity z < k :=
    lt_of_le_of_ne ((order_le_degree _ z).trans_eq (hH.degree w.bp)) (hm z)
  have hl := allocation (unit_clock hc) ho hd h.kp (fun z => by rw [unit_order hc.nz]; exact hm z)
  refine ⟨L,ho,mem_choices step (hn.force h w u step.step hH hm) ht (small 0)
    (hc.no_resonance 0) (fun _ => masses_pos ho.ne) (masses_sorted L) hl,?_⟩
  obtain ⟨α,_,hα,_,hP,_⟩ := hH.powers
  have parent (x : K) : Parent (centerFace (inward a b) (-((a:ℤ)*(r*k:ℕ))) 1 x P) r d
      (common d ((col H).rootMultiplicity 0 :: masses L)) :=
    of_orbits hc.nz h.rp hα x (centerFace_border w.first hP x) ho
  simp only [Choice.proceed,Choice.index,Bool.and_eq_true,Bool.or_eq_true,
    List.all_eq_true,decide_eq_true_eq]
  refine ⟨⟨mass hp hq w.coprime w.bp h.rp h.sp h.coprime hH ht (small 0),?_⟩,?_⟩
  · rcases (hc.no_resonance 0).lt_or_gt with h₀|h₀
    · exact .inl h₀
    exact .inr (ih (h.child w u hH 0 rfl h₀) (parent 0) (hp.zero_child w.first)
      (hq.zero_child w.second) (small 0))
  intro i hi
  obtain ⟨x,hx,rfl⟩ := realize hc.nz ho hi
  have hy := masses_pos ho.ne hi
  obtain ⟨q,hh,hq',hd'⟩ := hp.joint hH w.coprime w.bp h.rp hx hy
  have hq'' : q ≤ (masses L).sum/(col H).rootMultiplicity x := by
    rw [Nat.le_div_iff_mul_le hy]
    apply Nat.le_of_mul_le_mul_left _ w.bp
    rw [← mul_assoc]
    rwa [← show k - (col H).rootMultiplicity 0 = b*(masses L).sum by omega]
  refine ⟨someUpTo_of hq'' (decide_eq_true ⟨hh,hd'⟩),?_⟩
  rcases (hc.no_resonance x).lt_or_gt with ha|ha
  · exact .inl ha
  exact .inr ⟨ha,ih (h.child w u hH x rfl ha) (parent x) (hp.other_child w.first x)
    (hq.other_child w.second x) (small x)⟩

theorem check (h : Chart P Q r s D c k) (hn : Parent P r D n)
    (hp : Grid P A B t) (hq : Grid Q A B τ) (hf : k ≤ fuel) :
    tree r s fuel D c n A B k = true := by
  induction fuel generalizing P Q D c k n A B t τ with
  | zero => have := h.kp; omega
  | succ fuel ih =>
    rw [tree,Bool.or_eq_true]
    obtain ⟨U,V,a,b,d,e,path,h',w,u,he|⟨hlt,H,hH,hm⟩⟩ := h.resolve
    · obtain ⟨hp',hq'⟩ := path.grid_both h hp hq
      exact Or.inl (h'.gridEnd w u he hp' hq')
    obtain ⟨hp',hq'⟩ := path.grid_both h hp hq
    obtain ⟨L,_,h₁,h₂⟩ := kids (fuel := fuel) h' (transfer hn path.border_eq.1)
      hp' hq' w u hlt hH hm (fun hc hx hy hz hj => ih hc hx hy hz (by omega))
    exact Or.inr (List.any_eq_true.mpr ⟨_,h₁,h₂⟩)

theorem split (h : Chart P Q r s D c k) (hn : Parent P r D n)
    (hp : Grid P A B t) (hq : Grid Q A B τ)
    (w : Tie P Q r s k a b) (u : Cut r s D c k a b d e) (hlt : e < (r+s)*d)
    (hH : Split P Q H r s k a b) (hm : ∀ z : K, (col H).rootMultiplicity z ≠ k) :
    ∃ L : Polynomial K, Orbits (unitLeading (col H)) L b ((col H).rootMultiplicity 0) ∧
      (⟨a,b,d,e,(col H).rootMultiplicity 0,masses L⟩ : Choice) ∈ live r s D c n A B k := by
  obtain ⟨L,ho,h₁,h₂⟩ := kids (fuel := k-1) h hn hp hq w u hlt hH hm
    (fun hc hx hy hz hj => check hc hx hy hz (by omega))
  exact ⟨L,ho,List.mem_filter.mpr ⟨h₁,h₂⟩⟩

end J2.Cluster
