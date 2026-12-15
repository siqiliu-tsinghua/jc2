module

public import J2.DoubleRim.Three
public import J2.Cover.Full
public import J2.Poles.Translate
public import J2.Cluster.Unique

/-! # The fourteenfold column, diagonal bounds and four possible splits -/

@[expose] public section
noncomputable section
namespace J2.SevenPairs
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V T W G : Plane K} {J u v w p q z a b : K}
    {f g L : K[X]} {D c m n i j l N : ℕ}

structure Input (P Q R : Plane K) (f : K[X]) (J a d : K) : Prop
    extends Data 3 4 8 3 16 5 P Q R f J where
  sep : a ≠ 0
  root : f.rootMultiplicity 0 = 14
  light : f.rootMultiplicity a = 2
  levelP : Level (dir 1 1) P 48
  levelQ : Level (dir 1 1) Q 64
  rimP : Rim 24 P d
  rimQ : Rim 32 Q d

theorem input (h : Branch P Q H z 72 3 4 56 16 4 1 8 3 14) :
    ∃ U V R : Plane K, ∃ f J a d, Input U V R f J a d := by
  obtain ⟨U,V,W,F,J,g,hw,h₀,_⟩ := input_column h (γ := 5) rfl rfl
  have hn := pow_ne_zero 4 h.root_ne
  have hh := Cover.two_orders g.monic.ne_zero hn
  rw [hw,g.degree] at hh
  have := h.col_zero
  have hl : F.rootMultiplicity 0 = 2 := by omega
  have ht := g.translate (z^4)
  have h₁ : (F.comp (X+C (z^4))).rootMultiplicity 0 = 14 := by
    rw [order_comp g.monic.ne_zero (by rw [map_add,derivative_C]; simp),eval_add,eval_X,eval_C,zero_add,hw]
  have h₂ : (F.comp (X+C (z^4))).rootMultiplicity (-(z^4)) = 2 := by
    rw [order_comp g.monic.ne_zero (by rw [map_add,derivative_C]; simp),eval_add,eval_X,eval_C,neg_add_cancel,hl]
  obtain ⟨_,_,_,d,t,hp,hq,rp,rq⟩ := DoubleRim.rims ht (by decide) rfl
    (z := 0) (by rw [h₁]; decide) (by rw [h₁]; decide) (by decide)
  exact ⟨_,_,_,_,_,_,d,t,neg_ne_zero.mpr hn,h₁,h₂,hp,hq,rp,rq⟩

theorem options : live 3 4 8 3 2 0 1 14 =
    [⟨1,2,2,5,4,[1,1,1,1,1]⟩,⟨1,2,2,5,4,[4,1]⟩,
     ⟨1,2,2,5,0,[1,1,1,1,1,1,1]⟩,⟨1,2,2,5,0,[4,1,1,1]⟩] := by
  decide +kernel

open Opposite

def Shape (j : ℕ) (l : List ℕ) : Prop :=
  (j = 4 ∧ (l = [1,1,1,1,1] ∨ l = [4,1])) ∨
  (j = 0 ∧ (l = [1,1,1,1,1,1,1] ∨ l = [4,1,1,1]))

namespace Input
variable (h : Input P Q R f J a b)
include h

omit [IsAlgClosed K] [CharZero K] in
theorem factor : f = X^14 * (X-C a)^2 := two_roots h.monic h.sep h.degree h.root h.light

theorem split :
    ∃ (H : Plane K) (L : K[X]) (j : ℕ), Tie P Q 3 4 14 1 2 ∧ Cut 3 4 8 3 14 1 2 2 5 ∧
      Split P Q H 3 4 14 1 2 ∧ Orbits (GD.unitLeading (col H)) L 2 j ∧
      Shape j (masses L) := by
  have hp : Parent P 3 8 2 := by
    have hc : center (0:K) = AlgHom.id K (Plane K) := by ext i; fin_cases i <;> simp [center]
    simpa only [hc,AlgHom.id_apply] using
      (parent_of_order (D := 8) (by decide) h.monic.ne_zero h.first (dvd_of_eq h.light) 0)
  obtain ⟨U,V,a',b',d,e,path,g,t,u,he|⟨hlt,H,s,hm⟩⟩ :=
    (h.at_zero h.root (by decide)).resolve
  · exact absurd (g.gridEnd t u he (grid_one _) (grid_one _)) (by decide +kernel)
  obtain ⟨L,ho,hL⟩ := Cluster.split g (transfer hp path.border_eq.1)
    (grid_one _) (grid_one _) t u hlt s hm
  simp only [options,List.mem_cons,List.not_mem_nil,or_false,Choice.mk.injEq] at hL
  rcases hL with ⟨rfl,rfl,rfl,rfl,h₀,h₁⟩|⟨rfl,rfl,rfl,rfl,h₀,h₁⟩|
    ⟨rfl,rfl,rfl,rfl,h₀,h₁⟩|⟨rfl,rfl,rfl,rfl,h₀,h₁⟩
  all_goals
    obtain ⟨rfl,rfl⟩ := Sixfold.same path t (by decide)
    exact ⟨H,L,_,t,u,s,ho,by simp [Shape,h₀,h₁]⟩

end Input

end J2.SevenPairs
