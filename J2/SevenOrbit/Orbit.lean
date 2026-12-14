module

public import J2.Pivot.Groups
public import J2.Poles.NestedSplit

/-! # The four conjugate sevenfold points above the multiplicity-28 root -/

@[expose] public section
noncomputable section
namespace J2.SevenOrbit
open Polynomial Residue Cluster Opposite Pivot

variable {K L : Type*} [Field K] [Field L] {P Q H R U V : Plane K} {z J w α β : K} {f g : Polynomial K}

structure High (P Q : Plane K) (f : Polynomial K) (z J : K) : Prop
    extends Poles.Face 2 3 8 1 32 P Q f J where
  nz : z ≠ 0
  origin : f.rootMultiplicity 0 = 4
  heavy : f.rootMultiplicity z = 28
  unit : MonicY P 64
  leftBound : Bound (inward 2 1) P (-16)
  rightBound : Bound (inward 2 1) Q (-24)

def column (k : ℕ) (a : K) (P : Plane K) :=
  MvPolynomial.C a*reindex (mixed 2 1) k 1 P

theorem input [CharZero K] (h : Branch P Q H z 88 2 3 56 32 2 1 8 1 28) :
    ∃ α β J, High (column 16 α P) (column 24 β Q) (GD.unitLeading (col H)) (z^2) J := by
  obtain ⟨a,b,R,J,g⟩ := Cover.full_coordinates h (γ := 3) rfl rfl
  have hz := pow_ne_zero 2 h.root_ne
  have ho : (GD.unitLeading (col H)).rootMultiplicity (z^2) = 28 := by
    rw [GD.unit_order h.col_ne,h.col_order]
  refine ⟨a,b,J,g.toFace,hz,?_,ho,g.table.monic,Cover.original_bound h.leading_left.bound _,
    Cover.original_bound h.leading_right.bound _⟩
  have ht := Cover.two_orders g.monic.ne_zero hz
  rw [g.degree,ho,GD.unit_order h.col_ne] at ht
  rw [GD.unit_order h.col_ne]
  have := h.col_zero
  omega

def endpoint (z : K) (m : ℕ) (P : Plane K) := move z 1 4 m P

structure Fan (U V : Plane K) (S : Finset K) : Prop where
  count : S.card = 4
  degree : (border U).natDegree = 56
  order : ∀ t ∈ S, (border U).rootMultiplicity t = 14
  tie : ∀ t ∈ S, Tie (center t U) (center t V) 2 3 7 1 2

structure Opening (P Q : Plane K) (z : K) : Prop where
  p : Bound (inward 1 4) (center z P) (-56)
  q : Bound (inward 1 4) (center z Q) (-84)
  fan : ∃ S, Fan (endpoint z 56 P) (endpoint z 84 Q) S

open scoped Classical

variable [CharZero K] [IsAlgClosed K]

theorem High.opening (h : High P Q f z J) : Opening P Q z := by
  have hc := h.toFace.chart h.heavy (by decide)
  have hp : Parent (center z P) 2 8 4 :=
    parent_of_order (by decide) h.monic.ne_zero h.first (w := 0) (by rw [h.origin]) z
  obtain ⟨H,L,t,u,g,h₀,ho,hl⟩ := unique_split hc hp (by decide)
    (show live 2 3 8 1 4 0 1 28 = [⟨1,4,4,3,0,[7]⟩] by decide +kernel) (by decide)
  obtain ⟨hf,hd,⟨a,ha,hb⟩,_⟩ := g.normalized t
  let S := (GD.unitLeading (col H)).roots.toFinset
  have hh : ∀ v ∈ S, (col H).rootMultiplicity v = 7 := by
    intro v hv
    have h₁ := (GD.root_mem hf.ne_zero).mp hv
    have hn : v ≠ 0 := by
      intro he
      rw [he,GD.unit_order (g.col_ne t.bp),h₀] at h₁
      contradiction
    rw [ho.order hn] at h₁
    have hm := (masses_mem L).mpr ⟨v^4,(GD.root_mem ho.ne).mpr h₁,rfl⟩
    rw [hl,List.mem_singleton,← ho.order hn,GD.unit_order (g.col_ne t.bp)] at hm
    exact hm
  refine ⟨t.first,t.second,S,?_,?_,?_,?_⟩
  · have h₁ := Point.count_all (GD.unitLeading (col H))
    rw [Finset.sum_congr (s₁ := S) rfl (g := fun _ => 7) (fun v hv =>
      (GD.unit_order (g.col_ne t.bp) v).trans (hh v hv)),Finset.sum_const,smul_eq_mul,hd] at h₁
    omega
  · change (border (focus 1 4 (2*28) (center z P))).natDegree = 56
    rw [hb,natDegree_C_mul ha,natDegree_pow,hd]
  · intro v hv
    change (border (focus 1 4 (2*28) (center z P))).rootMultiplicity v = 14
    rw [hb,rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr ha)
      (pow_ne_zero _ hf.ne_zero)),rootMultiplicity_C,order_pow hf.ne_zero,
      GD.unit_order (g.col_ne t.bp),hh v hv]
  intro v hv
  exact HundredEight.seven_chart (hc.child t u g v (hh v hv) (by decide))

end J2.SevenOrbit
