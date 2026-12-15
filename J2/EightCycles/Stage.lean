module

public import J2.EightCycles.Orbits
public import J2.Poles.SimpleSquare
public import J2.Poles.Angle
public import J2.Residue.RootSum
public import J2.ThreeCycle.Split
public import J2.TwoFiftyTwo.Twenty.Split

/-! # The first nonzero residue of the twenty-fourfold point -/

@[expose] public section
noncomputable section
namespace J2.EightCycles
open Polynomial Residue Cluster Opposite GD

open scoped Classical
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q : Plane K}
  {i : ℕ} {v : K}

theorem options : live 2 3 9 2 9 0 1 24 = [⟨1,3,3,5,0,[1,1,1,1,1,1,1,1]⟩] := by
  decide +kernel

theorem resolve (g : Chart P Q 2 3 9 2 24) :
    ∃ H L, Tie P Q 2 3 24 1 3 ∧ Cut 2 3 9 2 24 1 3 3 5 ∧
      Split P Q H 2 3 24 1 3 ∧ Orbits (unitLeading (col H)) L 3 0 ∧ masses L = [1,1,1,1,1,1,1,1] := by
  obtain ⟨U,V,a,b,d,e,path,h,t,u,he|⟨hlt,H,s,hm⟩⟩ := g.resolve
  · exact absurd (h.gridEnd t u he (grid_one _) (grid_one _)) (by decide +kernel)
  have hn : Parent U 2 9 9 := fun _ _ h _ => h
  obtain ⟨L,ho,hL⟩ := Cluster.split h hn (grid_one _) (grid_one _) t u hlt s hm
  rw [options,List.mem_singleton,Choice.mk.injEq] at hL
  obtain ⟨rfl,rfl,rfl,rfl,h₀,hl⟩ := hL
  obtain ⟨rfl,rfl⟩ := Sixfold.same path t (by decide)
  rw [h₀] at ho
  exact ⟨H,L,t,u,s,ho,hl⟩

theorem critical (h : Chart P Q 2 3 9 2 24) (hv : Value P Q 48 96 i v)
    (hi : i ≤ 10) : v = 0 ↔ i < 10 := by
  obtain ⟨H,L,t,u,g,ho,hl⟩ := resolve h
  by_cases hh : i ≤ 8
  · exact iff_of_true (hv.early (by decide) t.ap t.bp t.first t.second
      (by omega) (by decide)) (by omega)
  have hh' := hv.next (by decide) t.ap t.bp t.first t.second (j := 3*i-25)
    (M := 120) (by omega) (by decide)
  obtain ⟨hm,hd,⟨α,ha,hp⟩,⟨β,hb,hq⟩⟩ := g.normalized t
  obtain ⟨w,hs,hw⟩ := hh'.root_sum (r := 2) (m := 24) hp ha hm hd (by decide) (by decide)
    (by omega)
  let F := unitLeading (col H)
  have hw' (z : K) (hz : z ∈ F.roots.toFinset) :
      Value (center z (focus 1 3 48 P)) (center z (focus 1 3 72 Q)) 2 120 (3*i-25) (w z) := by
    have hv' := hw z ((mem_roots hm.ne_zero).mp (Multiset.mem_toFinset.mp hz))
    rw [(unit_order ho hl hz).2] at hv'
    exact hv'
  have hc (z : K) (hz : z ∈ F.roots.toFinset) :=
    h.child t u g z ((GD.unit_order (g.col_ne t.bp) z).symm.trans
      (unit_order ho hl hz).2) (by decide)
  constructor
  · intro he
    by_contra! hi'
    have : i = 10 := by omega
    subst i
    rw [he] at hs
    obtain ⟨J,hJ,hj⟩ := Cluster.source h t u
    obtain ⟨S,hS,_⟩ := h.clock t u g
    have cp := t.first.focus_character (u := 2) t.bp (by decide) (by decide)
    have cq := t.second.focus_character (u := 2) t.bp (by decide) (by decide)
    have hn : 6*α^3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ ha)
    refine impossible (GD.unit_clock hS) ho hm hl
      (show J/↑(1:ℕ)*β/(6*α^3) ≠ 0 from
        div_ne_zero (mul_ne_zero (div_ne_zero hJ (by norm_num)) hb) hn) hs ?_ ?_
    · intro z hz y hy hy'
      exact Cover.agree cp cq (by decide) (by decide : 2*2 ≡ 1 [MOD 3])
        (by decide) (by decide) (by decide) (unit_order ho hl hz).1 hy' (hw' z hz) (hw' y hy)
    intro z hz
    have he := (hc z hz).simple_square (d := 1) hp hq hj (unit_order ho hl hz).2
      (by decide +kernel) (by decide) rfl rfl (by decide) (by decide) (hw' z hz)
    apply (eq_div_iff hn).mpr
    linear_combination he
  intro hi'
  rw [← hs]
  apply Finset.sum_eq_zero
  intro z hz
  obtain ⟨U,V,path,_,s⟩ := (hc z hz).forced (by decide +kernel)
    (by decide : Nat.Coprime 5 2) (by decide)
  exact ((hw' z hz).shifts (by decide) path).early (by decide) s.ap s.bp s.first s.second
    (by omega) (by decide)

end J2.EightCycles
