module

public import J2.TwoFiftyTwo.LevelTwo.Input
public import J2.TwoFiftyTwo.LevelTwo.Fives
public import J2.TwoFiftyTwo.LevelTwo.ThreeSum
public import J2.Poles.SimpleSquare
public import J2.Residue.ConjugatePair
public import J2.TwoForty.Triple.Away

/-! # The two possible splittings of the tenfold point at level two -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo.LevelTwo
open Polynomial Residue Poles Cluster Opposite

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K}
    {a b d e j : ℕ} {L : Polynomial K} {z : K}

theorem ten_options {xs : List ℕ}
    (h : (⟨a,b,d,e,j,xs⟩ : Choice) ∈ live 2 3 28 6 10 0 1 10) :
    (a = 2 ∧ b = 1 ∧ d = 8 ∧ e = 4 ∧ ∀ i ∈ j::xs, 0 < i → i = 5) ∨
    (a = 8 ∧ b = 3 ∧ d = 4 ∧ e = 10 ∧ j = 1 ∧ xs = [1,1,1]) := by
  have hh : (live 2 3 28 6 10 0 1 10).all (fun p =>
    (decide (p.a = 2 ∧ p.b = 1 ∧ p.d = 8 ∧ p.e = 4) &&
      (p.zero::p.orders).all (fun i => decide (0 < i → i = 5))) ||
    decide (p.a = 8 ∧ p.b = 3 ∧ p.d = 4 ∧ p.e = 10 ∧ p.zero = 1 ∧
      p.orders = [1,1,1])) = true := by decide +kernel
  simpa only [Bool.or_eq_true,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,and_assoc]
    using List.all_eq_true.mp hh _ h

theorem ten_ramified (h : Chart P Q 2 3 28 6 10) (t : Tie P Q 2 3 10 8 3)
    (u : Cut 2 3 28 6 10 8 3 4 10) (s : Split P Q H 2 3 10 8 3)
    (ho : Orbits (GD.unitLeading (col H)) L 3 1) (hl : masses L = [1,1,1])
    (hv : Value P Q 20 512 31 0) : False := by
  have hh := hv.next (by decide) t.ap t.bp t.first t.second (j := 5) (M := 120) rfl (by decide)
  obtain ⟨hm,hd,⟨α,ha,hp⟩,⟨β,hb,hq⟩⟩ := s.normalized t
  obtain ⟨J,hJ,hj⟩ := Cluster.source h t u
  obtain ⟨S,hS,_⟩ := h.clock t u s
  obtain ⟨a,ha',rfl⟩ := positions (GD.unit_clock hS) ho hm hl
  have hx : Decade 2 120 5 2 0 (focus 8 3 20 P) (focus 8 3 30 Q) (GD.unitLeading (col H)) (6*α^3)
      (J/↑(3:ℕ)*β) := by
    refine ⟨hm,hd,⟨α,ha,hp⟩,t.first.focus_character_of_dvd t.bp (by decide) (by decide),
      t.second.focus_character_of_dvd t.bp (by decide) (by decide),
      by decide,by decide,by decide,by simp [hJ,hb],?_⟩
    intro w hz v hv
    have hz' := (GD.unit_order (s.col_ne t.bp) w).symm.trans hz
    exact .inr ((h.child t u s w hz' (by decide)).simple_square hp hq hj hz
      (by decide +kernel) (by decide) rfl rfl (by decide) (by decide) hv)
  exact hx.impossible ho ha' hl hh

theorem ten (g : Chart P Q 2 3 28 6 10) (hv : Vanishes P Q 20 512 31) : False := by
  obtain ⟨U,V,a,b,d,e,path,g,t,u,he|⟨ht,H,s,hm⟩⟩ := g.resolve
  · exact absurd (g.gridEnd t u he (grid_one _) (grid_one _)) (by decide +kernel)
  obtain ⟨L,ho,hl⟩ := Cluster.split g g.parent_index (grid_one _) (grid_one _) t u ht s hm
  have hh := hv.shifts (by decide) path
  rcases ten_options hl with ⟨rfl,rfl,rfl,rfl,h₁⟩ | ⟨rfl,rfl,rfl,rfl,h₀,h₁⟩
  · exact ten_integral g t u s (fun z hp => h₁ _ (TwoForty.First.member (s.col_ne t.bp) ho z hp) hp) hh
  rw [h₀] at ho
  exact ten_ramified g t u s ho h₁ hh

theorem last (g : Routed P Q H z 2 3 70 14 70 14 7 1 28 6 10 ⟨70,14,[]⟩) : False := by
  obtain ⟨U,V,h,hv⟩ := vanish g.toBranch (by decide)
  exact ten h hv

end J2.TwoFiftyTwo.LevelTwo
