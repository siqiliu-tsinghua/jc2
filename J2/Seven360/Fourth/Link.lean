module

public import J2.Seven360.Side.End
public import J2.CommonRow.Arc
public import J2.Cover.Recover
public import J2.FourClusters.Descent
public import J2.Poles.Forced

/-! # The common index and the delayed fourfold point -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

namespace Fourth

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W Z : Plane K} {z a J r ε : K} {f M A B D E : K[X]}
    {b i j k l m n d : ℕ} {s : Finset K}

variable {w : K} {L' : ℕ → K[X]}

variable {α β u v c e : K}

open CommonRow Cluster

abbrev Route (P Q H : Plane K) (z : K) :=
  Routed P Q H z 2 3 96 24 76 20 4 1 4 3 7 ⟨96,12,[(⟨96,24,5,1,12⟩,[4])]⟩

abbrev ParentFace (P Q L : Plane K) :=
  PositiveSide P Q L 2 3 120 96 24 76 20 5 1 4 24 4

abbrev outer (P : Plane K) (m : ℕ) (a : K) :=
  MvPolynomial.C a*reindex (mixed 5 1) m 1 P

theorem index102 {α β : K} (g : Route P Q H z) (p : ParentFace P Q L)
    (ha : α ≠ 0) (hb : β ≠ 0)
    (h : Face 2 3 24 4 24 (outer P 48 α) (outer Q 72 β) f J)
    (hz : f.rootMultiplicity 0 = 20) :
    Index 2 3 24 116 (outer P 48 α) (outer Q 72 β) f 102 := by
  obtain ⟨i,hi⟩ := CommonRow.index h (z := 0) (by omega) (by omega)
  suffices i = 102 by rwa [← this]
  obtain ⟨hp,hu⟩ := gap (a := 1) p.first.bound g.leading_left.bound rfl rfl α (B := 20)
  obtain ⟨hq,hw⟩ := gap (a := 1) p.second.bound g.leading_right.bound rfl rfl β (B := 20)
  obtain ⟨_,_,_,he,hl,⟨u,hu₀,h₁⟩,⟨v,hv₀,h₂⟩,_⟩ := original g.toBranch ha hb
  have hh : Column 2 3 4 17 (focus 1 1 40 (outer P 48 α))
      (focus 1 1 60 (outer Q 72 β)) (col H) := by
    refine ⟨by decide,by decide,by decide,he,hl,⟨u,hu₀,?_⟩,⟨v,hv₀,?_⟩,J,h.jn,?_⟩
    · exact (congrArg border hu).trans ((border_ramify (by decide : 0 < 1) _).trans h₁)
    · exact (congrArg border hw).trans ((border_ramify (by decide : 0 < 1) _).trans h₂)
    have hj := inward_source hp hq h.equation
    simpa only [Int.cast_one,one_mul] using! hj
  have h₀ : center (0:K) = AlgHom.id K (Plane K) := by ext j; fin_cases j <;> simp [center]
  obtain ⟨_,j,he',ht⟩ := hi.descend (a := 1) (b := 1) (c := 1) hz
    (by rw [h₀]; exact .refl) (by decide) (by decide) (by decide)
    (by simpa [outer] using hp) (by simpa [outer] using hq) hh g.col_degree
  rw [ht.last (z := z^4) (by rw [g.col_order]; decide)] at he'
  omega


structure Satellite (P Q : Plane K) (A : K[X]) : Prop where
  ne : A.eval 0 ≠ 0
  shape : border P = X^40*(X-C (A.eval 0))^8
  first : Light.Deep 6 48 (translateY A P)
  second : Light.Deep 6 72 (translateY A Q)

theorem satellite (h : Face 2 3 24 4 24 P Q f J)
    (hi : Index 2 3 24 116 P Q f 102) (hz : f.rootMultiplicity 0 = 20)
    (ho : Orbits f M 1 20) (hm : Opposite.masses M = [4]) :
    ∃ A : K[X], Satellite P Q A := by
  obtain ⟨a,ha,he,_⟩ := ho.one_class hm
  obtain ⟨A,hA,h₁,h₂⟩ := hi.light_arc (by decide) h he (by decide)
    (by decide : 24 = 6*4) (by decide) (by
      intro a b m t _ _ _ hp hl hd
      omega)
  refine ⟨A,hA.trans_ne ha,?_,h₁,h₂⟩
  rw [hA,h.first,two_roots h.monic ha h.degree hz he,mul_pow,← pow_mul,← pow_mul]

omit [CharZero K] [IsAlgClosed K] in
theorem Satellite.split {Q' : Plane K} (t : Satellite P Q A) (hi : i < 400)
    (h : AtIndex P Q' 48 400 i v) :
    ∃ u w, Value P Q' 40 400 i u ∧
      Value (translateY A P) (translateY A Q') 8 400 i w ∧ v = u+w := by
  obtain ⟨u,w,h₁,h₂,h₃⟩ := h.split (by decide : 0 < 40) (by decide : 0 < 8)
    hi one_ne_zero t.ne.symm (by rw [map_one,one_mul,t.shape,map_zero,sub_zero])
  exact ⟨u,w,by simpa only [center,map_zero,add_zero,subst_id,AlgHom.id_apply] using h₁,
    FourClusters.recenter_value h₂ (by decide) rfl,h₃⟩

omit [CharZero K] [IsAlgClosed K] in
theorem Satellite.delay (t : Satellite P Q A)
    (h : Value (translateY A P) (W*translateY A Q) 8 400 i w) (hi : i < 30+n)
    (hn : n ≤ 12) (hw : x K^n ∣ zoom 6 1 W) : w = 0 := by
  have hv : x K^(n+72) ∣ zoom 6 1 (W*translateY A Q) := by
    rw [pow_add,map_mul]
    exact mul_dvd_mul hw ⟨_,zoom_eq t.second⟩
  by_contra h'
  have := h.zoom_min h' (by decide) (by decide : 0 < 6) (by decide : 0 < 1)
    t.first hv (by omega)
  omega

omit [CharZero K] [IsAlgClosed K] in
theorem Satellite.quiet (t : Satellite P Q A) : Side.Quiet P Q 20 29 := by
  intro G i a hl h
  obtain ⟨u,w,h₁,h₂,rfl⟩ := t.split (by omega) h
  rw [map_mul] at h₂
  rwa [t.delay h₂ (n := 0) (by omega) (by decide) (by simp),add_zero]

end Fourth

end J2.Seven360
