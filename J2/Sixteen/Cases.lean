module

public import J2.Sixteen.Integral
public import J2.Sixteen.Seventh
public import J2.Sixfold.Shift

/-! # The two remaining orbit patterns on the six-fifths slope -/

@[expose] public section
noncomputable section
namespace J2.Sixteen
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G R : Plane K} {z w v J : K} {f L : K[X]} {i j q : ℕ}
    {b : K} {a d e k n m N : ℕ}

def fifthOrders (l : List ℕ) : Prop := l = [1,1,1] ∨ l = [2,1]

structure Fifth (P Q R H : Plane K) (f L : K[X]) (J b : K) : Prop
    extends Column P Q R f J b, OnSlope P Q H 5 4 14 where
  placed : Placed P Q b
  orbits : Orbits (GD.unitLeading (col H)) L 5 1
  orders : fifthOrders (Opposite.masses L)

private def keep (u : Choice) : Bool :=
  decide ((u.a = 1 ∧ u.b = 1 ∧ u.d = 4 ∧ u.e = 3 ∧
    (u.zero = 7 ∨ 7 ∈ u.orders) ∧ (u.zero ≤ 1 ∨ u.zero = 7) ∧
      ∀ i ∈ u.orders, i ≤ 1 ∨ i = 7) ∨
    (u.a = 6 ∧ u.b = 7 ∧ u.d = 44 ∧ u.e = 22 ∧ u.zero = 9 ∧ u.orders = [1]) ∨
    (u.a = 6 ∧ u.b = 5 ∧ u.d = 4 ∧ u.e = 14 ∧ u.zero = 1 ∧
      (u.orders = [1,1,1] ∨ u.orders = [2,1])))

private theorem choices : (live 2 3 20 4 20 0 1 16).all keep = true := by
  decide +kernel

theorem reduce (h : Branch P Q H z 100 2 3 80 20 5 1 20 4 16) :
    ∃ U V R G : Plane K, ∃ f L J b, Fifth U V R G f L J b := by
  obtain ⟨P,Q,R,f,J,b,w,hp⟩ := column h
  obtain ⟨U,V,a,k,d,e,path,g,t,c,he|⟨hlt,G,s,hm⟩⟩ :=
    (w.at_zero w.root (by decide)).resolve
  · exact absurd (g.gridEnd t c he (grid_one _) (grid_one _)) (by decide +kernel)
  obtain ⟨L,ho,hL⟩ := Cluster.split g (n := 20) (fun _ _ hv _ => hv)
    (grid_one _) (grid_one _) t c hlt s hm
  have ht := List.all_eq_true.mp choices _ hL
  simp only [keep,decide_eq_true_eq] at ht
  rcases ht with ⟨rfl,rfl,rfl,rfl,hs⟩ | ⟨rfl,rfl,rfl,rfl,h₀,hl⟩ | ⟨rfl,rfl,rfl,rfl,h₀,hl⟩
  · obtain ⟨rfl,rfl⟩ := Sixfold.same path t (by decide)
    exact (seven w t c s ho hs).elim
  · obtain ⟨rfl,rfl⟩ := Sixfold.same path t (by decide)
    rw [h₀] at ho
    exact (seventh w ⟨t,c,s⟩ ho hl).elim
  obtain ⟨u,rfl,rfl⟩ := Sixfold.linear path t (by decide)
  rw [h₀] at ho
  exact ⟨_,_,_,_,_,_,_,_,w.shear (by decide : 0 < 1) (by decide) u,⟨t,c,s⟩,
    hp.shear (by decide) u,ho,hl⟩

end J2.Sixteen
