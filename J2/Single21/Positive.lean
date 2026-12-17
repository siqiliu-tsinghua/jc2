module

public import J2.Single21.Width
public import J2.Cluster.Tree

/-! # The twentyfold, elevenfold and fivefold alternatives at the single root -/

@[expose] public section
noncomputable section
namespace J2.Single21
open MvPolynomial Residue Cover Cluster Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q H : Plane K} {e k : ℕ} {z : K}

theorem terminal (g : Chart P Q 2 3 7 e k)
    (hc : e = 2 ∧ k = 20 ∨ e = 17 ∧ k = 11 ∨ e = 27 ∧ k = 5) :
    Tie P Q 2 3 k 1 3 := by
  obtain ⟨U,V,path,_,t⟩ := g.forced (by
    rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel)
    (by decide : Nat.Coprime 1 3) (by
      rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide)
  obtain ⟨rfl,rfl⟩ := Sixfold.same path t (by decide)
  exact t

set_option maxHeartbeats 3000000 in
theorem splits : (live 2 3 28 3 28 0 1 21).all (fun x => decide
    (x.a = 1 ∧ x.b = 1 ∧ x.d = 7 ∧ x.e = 2 ∧ (x.zero = 20 ∨ 20 ∈ x.orders) ∨
     x.a = 13 ∧ x.b = 10 ∧ x.d = 7 ∧ x.e = 17 ∧ x.zero = 11 ∨
     x.a = 21 ∧ x.b = 16 ∧ x.d = 7 ∧ x.e = 27 ∧ x.zero = 5)) = true := by decide +kernel

theorem profile (h : Chart P Q 2 3 28 3 21) :
    ∃ (h : ℕ) (t : K), Mode h ∧ End h 2 (move t P) ∧ End h 3 (move t Q) := by
  obtain ⟨U,V,i,j,d,e,path,h',w,u,he|⟨hlt,H,g,hm⟩⟩ := h.resolve
  · exact absurd (h'.gridEnd w u he (grid_one _) (grid_one _)) (by decide +kernel)
  have hn : Parent U 2 28 28 := fun _ _ h _ => h
  obtain ⟨L,ho,hc⟩ := Cluster.split h' hn (grid_one _) (grid_one _) w u hlt g hm
  have hs := List.all_eq_true.mp splits _ hc
  simp only [decide_eq_true_eq] at hs
  rcases hs with ⟨rfl,rfl,rfl,rfl,hz⟩ | ⟨rfl,rfl,rfl,rfl,hz⟩ | ⟨rfl,rfl,rfl,rfl,hz⟩
  · obtain ⟨rfl,rfl⟩ := Sixfold.same path w le_rfl
    obtain ⟨b,hb⟩ : ∃ b : K, (col H).rootMultiplicity b = 20 := by
      rcases hz with he|he
      · exact ⟨0,he⟩
      obtain ⟨b,_,hb⟩ := Cluster.realize (g.col_ne w.bp) ho he
      exact ⟨b,hb⟩
    have hh := h'.child w u g b hb (by decide)
    have ht := terminal hh (by decide)
    exact ⟨0,b,.inl rfl,flat w.first hh.first ht.first,flat w.second hh.second ht.second⟩
  · obtain ⟨b,rfl,rfl⟩ := Sixfold.linear path w (by decide)
    have hh := h'.child w u g 0 hz (by decide)
    have ht := terminal hh (by decide)
    exact ⟨3,b,.inr (.inl rfl),shifted w.first hh.first ht.first,shifted w.second hh.second ht.second⟩
  obtain ⟨b,rfl,rfl⟩ := Sixfold.linear path w (by decide)
  have hh := h'.child w u g 0 hz (by decide)
  have ht := terminal hh (by decide)
  exact ⟨5,b,.inr (.inr rfl),shifted w.first hh.first ht.first,shifted w.second hh.second ht.second⟩

structure Input (h : ℕ) (P Q : Plane K) (a b t J : K) : Prop where
  mode : Mode h
  an : a ≠ 0
  bn : b ≠ 0
  jn : J ≠ 0
  left : TwentyEightEnd.Side 4 1 56 b P
  right : TwentyEightEnd.Side 4 1 84 b Q
  start : Starts (center a P) 42
  first : End h 2 (move t (center a P))
  second : End h 3 (move t (center a Q))
  source : localJac 56 84 P Q = C J*x K^137

theorem input (g : Routed P Q H z 2 3 84 28 84 28 4 1 28 3 21 ⟨84,28,[]⟩) :
    ∃ h, ∃ U V : Plane K, ∃ a b t J, Input h U V a b t J := by
  obtain ⟨U,V,b,J,d⟩ := TwentyEightEnd.input g (.inl rfl) rfl (.inl rfl)
  obtain ⟨a,ha,ho,_⟩ := Cover.orbit g.toBranch
  obtain ⟨h,t,hm,hp,hq⟩ := profile (d.face.chart (ho a rfl) (by decide))
  exact ⟨h,U,V,a,b,t,J,hm,ha,d.bn,d.face.jn,d.left,d.right,
    (d.face.chart (ho a rfl) (by decide)).first,hp,hq,d.face.equation⟩

end J2.Single21
