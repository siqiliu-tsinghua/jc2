module

public import J2.NestedSix.Input
public import J2.Cluster.Unique
public import J2.PowerTrace.Side
public import J2.Cover.Orbit

/-! # Two equal centres on the outer side share a prescribed index -/

@[expose] public section
noncomputable section
namespace J2.NestedSix
open Polynomial Residue Poles
open scoped Classical

open Cluster CommonRow
variable {K : Type*} [Field K] {P Q R U V W H L T : Plane K}
    {f g A B F : K[X]} {a b u v w z J t d : K} {i j n m l k r : ℕ}

variable [CharZero K] [IsAlgClosed K] {G : Plane K} {α β : K} {p : K[X]}

structure Model (P Q R : Plane K) (f : K[X]) (J a : K) : Prop
    extends Data 2 3 20 5 20 7 P Q R f J where
  nz : a ≠ 0
  zero : f.rootMultiplicity 0 = 10
  other : f.rootMultiplicity a = 10
  idx : Index 2 3 20 95 P Q f 90

theorem model (g : Routed P Q H z 2 3 100 20 40 10 5 1 10 4 6 ⟨100,20,[(⟨100,20,6,1,20⟩,[10])]⟩) :
    ∃ (U V R : Plane K) (f : K[X]) (J a : K), Model U V R f J a := by
  obtain ⟨_,_,hp⟩ := g.legs
  obtain ⟨F,l,L,s,ho,hl⟩ := hp.head.orbits
  change PositiveSide P Q F 2 3 120 100 20 40 10 6 1 l 20 5 at s
  obtain ⟨a,ha,he⟩ := Cluster.realize s.col_ne ho (by rw [hl]; exact List.mem_singleton_self _)
  have h₁ : (GD.unitLeading (col F)).rootMultiplicity a = 10 := by
    rw [GD.unit_order s.col_ne,he]
  have hz : (GD.unitLeading (col F)).rootMultiplicity 0 = 10 := by
    rw [GD.unit_order s.col_ne,s.col_zero]
  obtain ⟨b,d,R,J,hb,hd,h⟩ := s.full_coordinates (γ := 7) rfl rfl (by decide)
  obtain ⟨i,hi⟩ := CommonRow.index h.toFace (z := 0) (by rw [hz]; decide) (by rw [hz]; decide)
  have hv : Index 2 3 20 95 (MvPolynomial.C b*columnAt 6 40 P)
      (MvPolynomial.C d*columnAt 6 60 Q) (GD.unitLeading (col F)) i := hi
  obtain ⟨j,hj,hs⟩ := hv.link g.toBranch (a := 1) s.first.bound s.second.bound hb hd hz
    rfl rfl (by decide) 1
  rw [show candidates 1 2 3 10 4 [6] = [45] by decide +kernel,List.mem_singleton] at hj
  obtain rfl : i = 90 := by omega
  exact ⟨_,_,_,_,_,a,h,ha,hz,h₁,hi⟩

theorem Model.split (h : Model P Q R f J a) (hz : f.rootMultiplicity z = 10) :
    ∃ H u, Tie (center z P) (center z Q) 2 3 10 1 1 ∧ Cut 2 3 20 5 10 1 1 10 4 ∧
      Split (center z P) (center z Q) H 2 3 10 1 1 ∧ (col H).rootMultiplicity u = 6 ∧
      ∀ w : K, w ≠ u → (col H).rootMultiplicity w ≤ 2 := by
  have hc := h.toData.toFace.chart hz (by decide)
  have ht := parent_of_order (r := 2) (D := 20) (by decide) h.monic.ne_zero h.first
    (dvd_of_eq hz) z
  obtain ⟨U,V,H,i,j,d,e,L,path,_,t,c,s,o,hm⟩ :=
    h.idx.choices hz hc ht (by decide +kernel)
  rw [show (live 2 3 20 5 10 0 1 10).filter (compatible 2 3 20 90) =
    [⟨1,1,10,4,6,[2,2]⟩,⟨1,1,10,4,2,[6,2]⟩,⟨1,1,10,4,0,[6,2,2]⟩] by decide +kernel] at hm
  simp only [List.mem_cons,Choice.mk.injEq,List.not_mem_nil,or_false] at hm
  rcases hm with ⟨rfl,rfl,rfl,rfl,h₀,hl⟩|⟨rfl,rfl,rfl,rfl,h₀,hl⟩|⟨rfl,rfl,rfl,rfl,h₀,hl⟩
  all_goals
    obtain ⟨rfl,rfl⟩ := Sixfold.same path t (by decide)
    have hn := s.col_ne t.bp
    have hg : ∃ u : K, (col H).rootMultiplicity u = 6 := by
      first | exact ⟨0,h₀⟩
            | obtain ⟨u,_,hu⟩ := Cluster.realize hn o (n := 6) (by rw [hl]; simp)
              exact ⟨u,hu⟩
    obtain ⟨u,hu⟩ := hg
    refine ⟨H,u,t,c,s,hu,?_⟩
    intro w hw
    have hh := Cover.two_orders hn hw
    rw [hu,s.degree t.bp] at hh
    by_cases he : w = 0
    · subst w; omega
    by_contra! hw'
    rw [← GD.unit_order hn,o.order he] at hw' hh
    have hm := (Opposite.masses_mem L).mpr ⟨w^1,(GD.root_mem o.ne).mpr
      (by omega),rfl⟩
    rw [hl] at hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    omega

end J2.NestedSix
