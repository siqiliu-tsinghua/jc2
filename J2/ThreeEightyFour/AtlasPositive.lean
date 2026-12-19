module

public import J2.ThreeEightyFour.AtlasMidpoint

/-! # Separating the six integral terminal profiles from the ramified forks -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open Single21 Polynomial Residue Cover Cluster Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {e k : ℕ} {z : K}

def ramified : List Choice := [⟨1,2,40,5,0,[12]⟩,⟨5,4,8,7,0,[2,1,1,1,1]⟩,
  ⟨5,4,8,7,0,[2,2,1,1]⟩,⟨5,4,8,7,0,[2,2,2]⟩,⟨5,4,8,7,0,[4,2]⟩]

theorem classify : firstList.all (fun x => decide
    (x.a = 1 ∧ x.b = 1 ∧ x.d = 8 ∧ x.e = 2 ∧ (x.zero = 23 ∨ 23 ∈ x.orders) ∨
     x.a = 5 ∧ x.b = 4 ∧ x.d = 8 ∧ x.e = 7 ∧ x.zero = 20 ∧ x.orders = [1] ∨
     x.a = 9 ∧ x.b = 7 ∧ x.d = 8 ∧ x.e = 12 ∧ x.zero = 17 ∨
     x.a = 17 ∧ x.b = 13 ∧ x.d = 8 ∧ x.e = 22 ∧ x.zero = 11 ∨
     x ∈ ramified)) = true := by decide +kernel

structure Fork (P Q U V H : Plane K) (L : K[X]) (w : Choice) : Prop where
  path : Shifts 2 3 3 24 P Q U V
  chart : Chart U V 2 3 32 3 24
  tie : Tie U V 2 3 24 w.a w.b
  cut : Cut 2 3 32 3 24 w.a w.b w.d w.e
  split : Split U V H 2 3 24 w.a w.b
  proper : ∀ a, (col H).rootMultiplicity a ≠ 24
  orbits : Orbits (GD.unitLeading (col H)) L w.b w.zero
  zero : (col H).rootMultiplicity 0 = w.zero
  orders : Opposite.masses L = w.orders

theorem terminal (g : Chart P Q 2 3 8 e k)
    (hp : Parent P 2 8 (if e = 7 then 1 else 8))
    (hc : e = 2 ∧ k = 23 ∨ e = 7 ∧ k = 20 ∨ e = 12 ∧ k = 17 ∨ e = 22 ∧ k = 11) :
    Tie P Q 2 3 k 1 3 := by
  obtain ⟨U,V,path,_,t⟩ := g.forced_grid hp (grid_one _) (grid_one _) (by
    rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel)
    (by decide : Nat.Coprime 1 3) (by
      rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide)
  obtain ⟨rfl,rfl⟩ := Sixfold.same path t (by decide)
  exact t

theorem profile (h : Chart P Q 2 3 32 3 24) :
    (∃ (h : ℕ) (t : K), Mode h ∧ End h 2 (move t P) ∧ End h 3 (move t Q)) ∨
      ∃ w U V H L, w ∈ ramified ∧ Fork P Q U V H L w := by
  obtain ⟨U,V,i,j,d,e,path,h',w,u,he|⟨hlt,H,g,hm⟩⟩ := h.resolve
  · exact absurd (h'.gridEnd w u he (grid_one _) (grid_one _)) (by decide +kernel)
  have hn : Parent U 2 32 32 := fun _ _ h _ => h
  obtain ⟨L,ho,hc⟩ := Cluster.split h' hn (grid_one _) (grid_one _) w u hlt g hm
  rw [first_list] at hc
  have hs := List.all_eq_true.mp classify _ hc
  simp only [decide_eq_true_eq] at hs
  rcases hs with ⟨rfl,rfl,rfl,rfl,hz⟩ | ⟨rfl,rfl,rfl,rfl,hz,hL⟩ | ⟨rfl,rfl,rfl,rfl,hz⟩ | ⟨rfl,rfl,rfl,rfl,hz⟩ | hr
  · left
    obtain ⟨rfl,rfl⟩ := Sixfold.same path w le_rfl
    obtain ⟨b,hb⟩ : ∃ b : K, (col H).rootMultiplicity b = 23 := by
      rcases hz with he|he
      · exact ⟨0,he⟩
      obtain ⟨b,_,hb⟩ := Cluster.realize (g.col_ne w.bp) ho he
      exact ⟨b,hb⟩
    have hh := h'.child w u g b hb (by decide)
    have ht := terminal hh (fun _ _ h _ => h) (.inl ⟨rfl,rfl⟩)
    exact ⟨0,b,.inl rfl,flat w.first hh.first ht.first,flat w.second hh.second ht.second⟩
  · left
    obtain ⟨b,rfl,rfl⟩ := Sixfold.linear path w (by decide)
    have hh := h'.child w u g 0 hz (by decide)
    obtain ⟨α,_,hα,_,hP,_⟩ := g.powers
    have hp := of_orbits (D := 8) (g.col_ne w.bp) h'.rp hα 0
      (centerFace_border w.first hP 0) ho
    rw [hL,hz] at hp
    have ht := terminal hh hp (by decide)
    exact ⟨1,b,.inr (.inl rfl),shifted w.first hh.first ht.first,shifted w.second hh.second ht.second⟩
  · left
    obtain ⟨b,rfl,rfl⟩ := Sixfold.linear path w (by decide)
    have hh := h'.child w u g 0 hz (by decide)
    have ht := terminal hh (fun _ _ h _ => h) (by decide)
    exact ⟨2,b,.inr (.inr (.inl rfl)),shifted w.first hh.first ht.first,shifted w.second hh.second ht.second⟩
  · left
    obtain ⟨b,rfl,rfl⟩ := Sixfold.linear path w (by decide)
    have hh := h'.child w u g 0 hz (by decide)
    have ht := terminal hh (fun _ _ h _ => h) (by decide)
    exact ⟨4,b,.inr (.inr (.inr rfl)),shifted w.first hh.first ht.first,shifted w.second hh.second ht.second⟩
  exact .inr ⟨_,U,V,H,L,hr,path,h',w,u,g,hm,ho,rfl,rfl⟩

structure Remaining (P Q : Plane K) (f : K[X]) (a b J : K) : Prop
    extends Data 4 1 3 P Q f b J where
  an : a ≠ 0
  heavy : f.rootMultiplicity a = 24
  small : 8 ≤ f.rootMultiplicity 0
  fork : ∃ w U V H L, w ∈ ramified ∧ Fork (center a P) (center a Q) U V H L w

theorem separate (g : Routed P Q H z 2 3 96 32 96 32 4 1 32 3 24 ⟨96,32,[]⟩) :
    (∃ (n : ℕ) (A B C D E F G : K[X]) (u v z w J : K), System n A B C D E F G u v z w J) ∨
    (∃ U V f a b J, Remaining (K := K) U V f a b J) := by
  obtain ⟨U,V,b,J,d⟩ := input g (.inl rfl) rfl (.inl rfl)
  obtain ⟨a,ha,ho,_⟩ := Cover.orbit g.toBranch
  have hc := d.face.chart (ho a rfl) (by decide)
  rcases profile hc with ⟨h,t,hm,hp,hq⟩|hr
  · have hu : Input h U V a b t J :=
      ⟨hm,ha,d.bn,d.face.jn,d.left,d.right,hc.first,hp,hq,d.face.equation⟩
    obtain ⟨_,_,_,_,_,ht⟩ := hu.reduce
    exact .inl ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,ht.system⟩
  refine .inr ⟨_,_,_,_,_,_,d,ha,ho a rfl,?_,hr⟩
  rw [GD.unit_order g.toBranch.col_ne]
  have := g.toBranch.col_zero
  omega

end J2.ThreeEightyFour.Atlas
