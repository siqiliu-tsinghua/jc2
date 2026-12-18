module

public import J2.SevenPairs.Stage
public import J2.Path.Witness

/-! # The two primitive ratios at the fourteenfold point -/

@[expose] public section
noncomputable section
namespace J2.Fourteen360
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V T W G : Plane K} {J u v w p q z a b : K}
    {f g L : K[X]} {r k i j m n : ℕ}

structure Input (r : ℕ) (P Q R : Plane K) (f : K[X]) (J a d : K) : Prop
    extends Data r 5 8 3 16 5 P Q R f J where
  sep : a ≠ 0
  root : f.rootMultiplicity 0 = 14
  light : f.rootMultiplicity a = 2
  levelP : Level (dir 1 1) P (r*16)
  levelQ : Level (dir 1 1) Q 80
  rimP : Rim (r*8) P d
  rimQ : Rim 40 Q d

theorem input (h : Branch P Q H z 72 r 5 56 16 4 1 8 3 14) :
    ∃ U V R : Plane K, ∃ f J a d, Input r U V R f J a d := by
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

open Opposite

structure Focused (r : ℕ) (P Q : Plane K) (a : K) (g : K[X]) : Prop where
  sep : a ≠ 0
  tie : Tie P Q r 5 14 1 2
  monic : g.Monic
  degree : g.natDegree = 14
  first : border (focus 1 2 (r*14) P) = SevenPairs.stem a g^r
  second : border (focus 1 2 (5*14) Q) = SevenPairs.stem a g^5
  equation : ∃ J : K, J ≠ 0 ∧ localJac (↑(r*2:ℕ)) (↑(5*2:ℕ))
    (focus 1 2 (r*14) P) (focus 1 2 (5*14) Q) = MvPolynomial.C J*x K^((r+5)*2-5)
  clock : ∃ S, Clock 5 2 g S (-(↑(2:ℕ):K)/↑r)
  child : ∀ z : K, ∀ m : ℕ, g.rootMultiplicity z = m → 0 < m →
    Chart (center z (focus 1 2 (r*14) P)) (center z (focus 1 2 (5*14) Q)) r 5 2 5 m

namespace Input
variable (h : Input r P Q R f J a b)
include h

omit [IsAlgClosed K] [CharZero K] in
theorem factor : f = X^14 * (X-C a)^2 := two_roots h.monic h.sep h.degree h.root h.light

open GD in
theorem zoom {l : List ℕ}
    (he : Sieve.gridEnd r 5 8 3 0 1 14 = false)
    (hl : live r 5 8 3 2 0 1 14 = [⟨1,2,2,5,0,l⟩]) :
    ∃ g L, Focused r P Q a g ∧ Orbits g L 2 0 ∧ masses L = l := by
  have hp : Parent P r 8 2 := by
    have hc : center (0:K) = AlgHom.id K (Plane K) := by ext i; fin_cases i <;> simp [center]
    simpa only [hc,AlgHom.id_apply] using
      (parent_of_order (D := 8) (by have := h.left; omega) h.monic.ne_zero h.first (dvd_of_eq h.light) 0)
  have hc := h.at_zero h.root (by decide)
  obtain ⟨H,L,t,u,s,_,ho,hs⟩ := unique_split hc hp he hl (by decide)
  obtain ⟨hm,hd,hp,hq⟩ := s.normalized t
  obtain ⟨S,ht,_⟩ := hc.clock t u s
  refine ⟨unitLeading (col H),L,⟨h.sep,t,hm,hd,?_,?_,Cluster.source hc t u,⟨S,unit_clock ht⟩,?_⟩,ho,hs⟩
  · exact SevenPairs.front_pair (r := r) (P := P) (a := a) hm hd t.first
      (by rw [h.first,h.factor]) hp
  · exact SevenPairs.front_pair (r := 5) (P := Q) (a := a) hm hd t.second
      (by rw [h.second,h.factor]) hq
  intro z m hz hm'
  rw [unit_order (s.col_ne t.bp)] at hz
  exact hc.child t u s z hz (by omega)

end Input

theorem Input.pairs (h : Input 2 P Q R f J a b) :
    ∃ g, Focused 2 P Q a g ∧ SevenPairs.Plain g := by
  obtain ⟨g,L,s,t⟩ := h.zoom (l := [1,1,1,1,1,1,1]) (by decide +kernel) (by decide +kernel)
  exact ⟨g,s,L,t⟩

theorem Input.sevens (h : Input 3 P Q R f J a b) :
    ∃ g L, Focused 3 P Q a g ∧ Orbits g L 2 0 ∧ masses L = [7] :=
  h.zoom (by decide +kernel) (by decide +kernel)

end J2.Fourteen360
