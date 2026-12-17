module

public import J2.Mother26.Frame
public import J2.Mother26.Sixth
public import J2.Sixfold.Shift

/-! # The unique split into two elevenfold and four simple roots -/

@[expose] public section
noncomputable section
namespace J2.Mother26
open Polynomial Residue Cover Poles Cluster

variable {K : Type*} [Field K] {P Q H U V T R : Plane K}
    {a b z t w J : K} {f g L : K[X]} {m n e k i j l : ℕ}

open Opposite

structure Pair (P Q : Plane K) (f : K[X]) (z J : K) : Prop
    extends Face 2 3 6 3 26 P Q f J where
  unit : z ≠ 0
  axis : f.rootMultiplicity 0 = 0
  roots : ∀ t, t^2 = z^2 → f.rootMultiplicity t = 11
  rest : ∀ t, t^2 ≠ z^2 → f.rootMultiplicity t ≤ 1

structure Split26 (P Q H : Plane K) (z : K) : Prop where
  tie : Tie P Q 2 3 26 1 2
  cut : Cut 2 3 16 2 26 1 2 6 3
  split : Split P Q H 2 3 26 1 2
  unit : z ≠ 0
  root : (col H).rootMultiplicity z = 11
  axis : (col H).rootMultiplicity 0 = 0
  orbit : ∃ L, Orbits (GD.unitLeading (col H)) L 2 0 ∧ masses L = [11,1,1]

variable [CharZero K] [IsAlgClosed K]

theorem Frame.resolve (h : Frame P Q f a J) :
    ∃ H z, Split26 (center a P) (center a Q) H z := by
  have hh := h.toFace.chart h.root (by decide)
  obtain ⟨U,V,i,j,d,e,path,c,t,u,he|⟨hlt,H,g,hm⟩⟩ := hh.resolve
  · exact absurd (c.gridEnd t u he (grid_one _) (grid_one _)) (by decide +kernel)
  have hn : Parent U 2 16 16 := fun _ _ h _ => h
  obtain ⟨L,ho,hl⟩ := Cluster.split c hn (grid_one _) (grid_one _) t u hlt g hm
  rw [show live 2 3 16 2 16 0 1 26 = [⟨1,2,6,3,0,[11,1,1]⟩] by decide +kernel,
    List.mem_singleton,Choice.mk.injEq] at hl
  obtain ⟨rfl,rfl,rfl,rfl,h₀,hl⟩ := hl
  obtain ⟨rfl,rfl⟩ := Sixfold.same path t (by decide)
  obtain ⟨z,hz,hr⟩ := Cluster.realize (g.col_ne t.bp) ho (show 11 ∈ masses L by simp [hl])
  rw [h₀] at ho
  exact ⟨H,z,t,u,g,hz,hr,h₀,L,ho,hl⟩

theorem Split26.child (s : Split26 P Q H z) (h : Chart P Q 2 3 16 2 26) :
    ∃ a b J, a ≠ 0 ∧ b ≠ 0 ∧
      Pair (MvPolynomial.C a*focus 1 2 52 P) (MvPolynomial.C b*focus 1 2 78 Q)
        (GD.unitLeading (col H)) z J := by
  classical
  obtain ⟨a,b,J,ha,hb,hg⟩ := normalized_child h s.tie s.cut s.split
  obtain ⟨L,ho,hl⟩ := s.orbit
  have hz : L.rootMultiplicity (z^2) = 11 := by
    rw [← ho.order s.unit,GD.unit_order (s.split.col_ne s.tie.bp),s.root]
  refine ⟨a,b,J,ha,hb,hg,s.unit,by rw [GD.unit_order (s.split.col_ne s.tie.bp),s.axis],?_,?_⟩
  · intro t ht
    rw [ho.order (fun he => pow_ne_zero 2 s.unit (by rw [← ht,he]; simp)),ht,hz]
  intro t ht
  by_cases hr : t = 0
  · rw [hr,GD.unit_order (s.split.col_ne s.tie.bp),s.axis]
    decide
  rw [ho.order hr]
  have hd : L.natDegree = 13 := by rw [← masses_total,hl]; rfl
  have hm := Cover.two_orders ho.ne ht
  rw [hz,hd] at hm
  by_cases hp : L.IsRoot (t^2)
  · have hx := (masses_mem L).mpr
      ⟨_,Multiset.mem_toFinset.mpr ((Polynomial.mem_roots ho.ne).mpr hp),rfl⟩
    simp [hl] at hx
    omega
  rw [rootMultiplicity_eq_zero hp]
  decide

theorem Pair.terminal (h : Pair P Q f z J) (ht : t^2 = z^2) :
    Tie (center t P) (center t Q) 2 3 11 1 2 := by
  obtain ⟨U,V,p,_,g⟩ := (h.chart (h.roots t ht) (by decide)).forced
    (a := 1) (b := 2) (by decide +kernel) (by decide) rfl
  obtain ⟨rfl,rfl⟩ := Sixfold.same p g (by decide)
  exact g


end J2.Mother26
