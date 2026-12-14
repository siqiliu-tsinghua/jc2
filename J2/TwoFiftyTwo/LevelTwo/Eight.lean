module

public import J2.TwoFiftyTwo.LevelTwo.Input
public import J2.Poles.OriginSquare
public import J2.Residue.RootSum
public import J2.Poles.SimpleSquare
public import J2.Cluster.Normalized
public import J2.Residue.Descend
public import J2.Seven.Entry

/-! # The sevenfold child and the seven simple conjugates of the eightfold point -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo.LevelTwo
open Polynomial Poles Residue Cluster Opposite

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K}
    {a b d e j : ℕ} {L : Polynomial K} {z : K}

theorem eight_options {xs : List ℕ}
    (h : (⟨a,b,d,e,j,xs⟩ : Choice) ∈ live 2 3 28 6 8 0 1 8) :
    (a = 3 ∧ b = 1 ∧ d = 4 ∧ e = 3 ∧ 7 ∈ j::xs) ∨
    (a = 24 ∧ b = 7 ∧ d = 4 ∧ e = 18 ∧ j = 1 ∧ xs = [1]) := by
  have hh : (live 2 3 28 6 8 0 1 8).all (fun p =>
    decide ((p.a = 3 ∧ p.b = 1 ∧ p.d = 4 ∧ p.e = 3 ∧ 7 ∈ p.zero::p.orders) ∨
      (p.a = 24 ∧ p.b = 7 ∧ p.d = 4 ∧ p.e = 18 ∧ p.zero = 1 ∧ p.orders = [1]))) =
      true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hh _ h)

theorem eight_integral (h : Chart P Q 2 3 28 6 8) (t : Tie P Q 2 3 8 3 1)
    (u : Cut 2 3 28 6 8 3 1 4 3) (g : Split P Q H 2 3 8 3 1)
    (hz : (col H).rootMultiplicity z = 7) (hv : Value P Q 16 512 31 0) : False := by
  have hh := hv.next (by decide) t.ap t.bp t.first t.second (j := 4) (M := 32) rfl (by decide)
  obtain ⟨B,R,hr,he⟩ := hh
  obtain ⟨hm,hd,⟨α,ha,hp⟩,_⟩ := g.normalized t
  have hb := hr.border_of_degree (by decide) (hm.pow 2) (by rw [natDegree_pow,hd]) ha hp
  have hl := (GD.unit_order (g.col_ne t.bp) z).trans hz
  have ht := hr.select (show (border B).rootMultiplicity z = 14 by
    rw [hb,order_pow hm.ne_zero,hl]) (by decide) (by decide) (i := 4) (by decide)
    (h.focus_source t u) (by
      intro w hw _
      have := Cover.two_orders hm.ne_zero hw
      rw [hb,order_pow hm.ne_zero]
      norm_num
      omega)
  rw [he] at ht
  exact Seven.no_vanish_chart (h.child t u g z hz (by decide)) ht

theorem eight_ramified (h : Chart P Q 2 3 28 6 8) (t : Tie P Q 2 3 8 24 7)
    (u : Cut 2 3 28 6 8 24 7 4 18) (g : Split P Q H 2 3 8 24 7)
    (ho : Orbits (GD.unitLeading (col H)) L 7 1) (hl : masses L = [1])
    (hv : Value P Q 16 512 31 0) : False := by
  have hh := hv.next (by decide) t.ap t.bp t.first t.second (j := 1) (M := 32) rfl (by decide)
  obtain ⟨hm,hd,⟨α,ha,hp⟩,⟨β,hb,hq⟩⟩ := g.normalized t
  have hL : L.natDegree ≤ 1 := by rw [← masses_total,hl]; decide
  obtain ⟨v,he,hv'⟩ := hh.root_sum (r := 2) (m := 8) hp ha hm hd (by decide) (by decide)
    (by decide)
  obtain ⟨J,hJ,hj⟩ := Cluster.source h t u
  apply ho.square_nonzero hL (A := 6*α^3) (mul_ne_zero (div_ne_zero hJ
    (by norm_num : ((7:ℕ):K) ≠ 0)) hb) _ he
  intro w hw
  have hz := ho.linear_order hL hw
  have hz' := (GD.unit_order (g.col_ne t.bp) w).symm.trans hz
  have ht := hv' w hw
  rw [hz] at ht
  exact (h.child t u g w hz' (by decide)).simple_square hp hq hj hz (by decide +kernel)
    (by decide) rfl rfl (by decide) (by decide) ht

theorem eight (g : Chart P Q 2 3 28 6 8) (hv : Vanishes P Q 16 512 31) : False := by
  obtain ⟨U,V,a,b,d,e,path,g,t,u,he|⟨ht,H,s,hm⟩⟩ := g.resolve
  · exact absurd (g.gridEnd t u he (grid_one _) (grid_one _)) (by decide +kernel)
  obtain ⟨L,ho,hl⟩ := Cluster.split g g.parent_index (grid_one _) (grid_one _) t u ht s hm
  have hh := hv.shifts (by decide) path
  rcases eight_options hl with ⟨rfl,rfl,rfl,rfl,h₁⟩ | ⟨rfl,rfl,rfl,rfl,h₀,h₁⟩
  · rcases List.mem_cons.mp h₁ with h₀|h₀
    · exact eight_integral g t u s h₀.symm hh
    obtain ⟨z,_,hz⟩ := Cluster.realize (s.col_ne t.bp) ho h₀
    exact eight_integral g t u s hz hh
  rw [h₀] at ho
  exact eight_ramified g t u s ho h₁ hh

theorem twentieth (g : Routed P Q H z 2 3 70 14 70 14 7 1 28 6 8 ⟨70,14,[]⟩) : False := by
  obtain ⟨U,V,h,hv⟩ := vanish g.toBranch (by decide)
  exact eight h hv

end J2.TwoFiftyTwo.LevelTwo
