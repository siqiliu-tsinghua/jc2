module

public import J2.TwoForty.Twins.Input
public import J2.Twin.Compare
public import J2.Residue.Drift

/-! # The fourteen possible splittings of the second fivefold cluster -/

@[expose] public section
noncomputable section
namespace J2.TwoForty.Twins
open MvPolynomial Poles Twin Residue

variable {K : Type*} [Field K] {P Q U V A B H : Plane K} {f g F S : Polynomial K}
    {α β J z : K} {a b d e r k : ℕ}

structure Frame (P Q A B : Plane K) (f F : Polynomial K) (α J : K) : Prop where
  mothers : Mothers P Q J 30 9
  first : Level (dir 1 3) P 20
  second : Level (dir 1 3) Q 30
  left : Left A B f J
  carry : Carry (center 0 P) (center 0 Q) A B α (along F)

structure Right (P Q U V : Plane K) (g S : Polynomial K) (β J : K) (a b d e k : ℕ) : Prop where
  ap : 0 < a
  bp : 0 < b
  hp : Bound (inward a b) U (-((a:ℤ)*↑(10:ℕ)))
  hq : Bound (inward a b) V (-((a:ℤ)*↑(15:ℕ)))
  carry : Carry (center (-1) P) (center (-1) Q) U V β (along S)
  side : Side (child a b 10 U) (-(child a b 15 V)) g (-(b:K)*J) d e
  cap : ∀ z, g.rootMultiplicity z ≤ k
  orbits : ∃ R, Orbits g R b (g.rootMultiplicity 0)

open Cluster Opposite
open scoped Classical

theorem options {xs : List ℕ}
    (hm : (⟨a,b,d,e,r,xs⟩ : Choice) ∈ live 2 3 30 9 5 0 1 5) :
    (a = 5 ∧ b = 1 ∧ d = 5 ∧ e = 4 ∧ ∀ i ∈ r::xs, i ≤ 3) ∨
    (a = 9 ∧ b = 2 ∧ d = 15 ∧ e = 9 ∧ ∀ i ∈ r::xs, i ≤ 2) ∨
    (a = 23 ∧ b = 4 ∧ d = 5 ∧ e = 13 ∧ ∀ i ∈ r::xs, i ≤ 1) := by
  have hh : (live 2 3 30 9 5 0 1 5).all (fun p =>
    (decide (p.a = 5 ∧ p.b = 1 ∧ p.d = 5 ∧ p.e = 4) && (p.zero::p.orders).all (· ≤ 3)) ||
    (decide (p.a = 9 ∧ p.b = 2 ∧ p.d = 15 ∧ p.e = 9) && (p.zero::p.orders).all (· ≤ 2)) ||
    (decide (p.a = 23 ∧ p.b = 4 ∧ p.d = 5 ∧ p.e = 13) && (p.zero::p.orders).all (· ≤ 1))) = true :=
    by decide +kernel
  simpa only [Bool.or_eq_true,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,and_assoc,
    or_assoc] using List.all_eq_true.mp hh _ hm

variable [CharZero K] [IsAlgClosed K]

theorem prepare (hu : UpperPair A B J) (h : Left A B f J) (hp : Level (dir 1 11) A 20) :
    ∃ P Q F α, Frame P Q A B f F α J := by
  obtain ⟨P,Q,⟨α,F,ha⟩,hs,_,_,h₁,h₂⟩ := hu.lower_preserving
    (fun U V => Drift U V A B) (fun z hi hd => hd.pull (by omega) z)
    (.refl _ _) (by decide) hp (w := dir 0 0) (by simp)
    (d := 0) (e := 0) (by intro t _; simp [wt_dir]) (by intro t _; simp [wt_dir])
  refine ⟨P,Q,F,α,⟨by decide,by decide,by decide,hs.first,hs.second,hs.jn,hs.equation⟩,h₁,h₂,h,?_⟩
  rw [center_id]; exact ha

theorem Frame.away (h : Frame P Q A B f F α J) :
    ∃ U V g S β, Right P Q U V g S β J 5 1 5 4 3 ∨
      Right P Q U V g S β J 9 2 15 9 2 ∨ Right P Q U V g S β J 23 4 5 13 1 := by
  obtain ⟨U,V,a,b,d,e,path,h',t,u,he|⟨hlt,H,s,hm⟩⟩ := h.mothers.right.resolve
  · exact absurd (h'.gridEnd t u he (grid_one _) (grid_one _)) (by decide +kernel)
  obtain ⟨L,ho,hL⟩ := Cluster.split h' (Twin.parent h') (grid_one _) (grid_one _) t u hlt s hm
  obtain ⟨β,S,ht⟩ := path.drift
  have hv {k : ℕ} (hh : ∀ i ∈ (col H).rootMultiplicity 0::masses L, i ≤ k) :
      Right P Q U V (GD.unitLeading (col H)) S β J a b d e k :=
    ⟨t.ap,t.bp,t.first,t.second,ht,h.mothers.away_side path t u s,cap (s.col_ne t.bp) ho hh,
      L,by rw [GD.unit_order (s.col_ne t.bp)]; exact ho⟩
  refine ⟨U,V,GD.unitLeading (col H),S,β,?_⟩
  rcases options hL with ⟨rfl,rfl,rfl,rfl,hk⟩ | ⟨rfl,rfl,rfl,rfl,hk⟩ | ⟨rfl,rfl,rfl,rfl,hk⟩
  · exact .inl (hv hk)
  · exact .inr (.inl (hv hk))
  · exact .inr (.inr (hv hk))

abbrev read (a b : ℕ) (z α : K) (F : Polynomial K) :=
  test a b z α (zoom a b (along F))

omit [CharZero K] [IsAlgClosed K] in
theorem Frame.compare {G L W : Plane K} {i j l m n p : ℕ} (h : Frame P Q A B f F α J)
    (u : Right P Q U V g S β J a b d e k)
    (hg : Bound (dir 1 3) G (↑(p*3:ℕ))) (hi : (p+11)*3 < i)
    (he : read 5 1 0 α F G = x K^m*L)
    (hf : read a b (-1) β S G = x K^n*W)
    (hj : i+5*9 = j+(5*15+m)) (hl : b*i+a*9 = l+(a*15+n))
    (hm : i < 512) (hn : 5*10+(5*15+m+128) ≤ 512)
    (hu : a*10+(a*15+n+128) ≤ b*512) :
    ∃ v, Twin.Moment (child 5 1 10 A) (child 5 1 15 B) L j v ∧
      Twin.Moment (child a b 10 U) (-(child a b 15 V)) W l v := by
  obtain ⟨v,h₁,h₂⟩ := h.mothers.split (by decide : 0 < 3) h.first h.second hg hi hm
  have h₃ := Carry.descend h.carry h₁ (by decide) (by decide) (by decide) (n := 15)
    h.left.lowP h.left.lowQ he (by simpa using hj) hn
  have h₄ : Twin.Moment (child a b 10 U) (child a b 15 V) W l (-v) :=
    Carry.descend u.carry h₂ (by decide) u.ap u.bp u.hp u.hq hf hl hu
  exact ⟨v,h₃,by simpa using h₄.neg⟩

end J2.TwoForty.Twins
