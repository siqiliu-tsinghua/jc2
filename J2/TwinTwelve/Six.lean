module

public import J2.TwinTwelve.Cases
public import J2.TwinTwelve.Spectrum

/-! # The two sixfold children force index 98 on the common column -/

@[expose] public section
noncomputable section
namespace J2.TwinTwelve
open Polynomial Residue Cover Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V H : Plane K} {f : K[X]} {a b z J : K}
    {T W : Plane K} {g m : K[X]} {d i j n : ℕ} {p q w c : K}
    {F G : ℕ → Plane K → Plane K → Plane K}

structure Six (P Q U V H : Plane K) (z : K) : Prop where
  path : Shifts 2 3 4 6 P Q U V
  chart : Chart U V 2 3 16 4 6
  tie : Tie U V 2 3 6 5 2
  cut : Cut 2 3 16 4 6 5 2 2 3
  split : Split U V H 2 3 6 5 2
  ne : z ≠ 0
  order : (col H).rootMultiplicity z = 3

theorem six (h : Chart P Q 2 3 16 4 6) : ∃ U V H z, Six P Q U V H z := by
  obtain ⟨U,V,a,b,d,e,path,c,t,u,he|⟨hlt,H,g,hm⟩⟩ := h.resolve
  · exact absurd (c.gridEnd t u he (grid_one _) (grid_one _)) (by decide +kernel)
  have hn : Parent U 2 16 16 := fun _ _ h _ => h
  obtain ⟨L,ho,hl⟩ := Cluster.split c hn (grid_one _) (grid_one _) t u hlt g hm
  rw [show live 2 3 16 4 16 0 1 6 = [⟨5,2,2,3,0,[3]⟩] by decide +kernel,
    List.mem_singleton,Choice.mk.injEq] at hl
  obtain ⟨rfl,rfl,rfl,rfl,_,hl⟩ := hl
  obtain ⟨z,hz,hh⟩ := Cluster.realize (g.col_ne t.bp) ho
    (show 3 ∈ Opposite.masses L by simp [hl])
  exact ⟨U,V,H,z,path,c,t,u,g,hz,hh⟩

theorem six_index (h : Chart (center z P) (center z Q) 2 3 16 4 6)
    (hz : f.rootMultiplicity z = 6) (hi : Index 2 3 16 76 P Q f i) : i = 56 := by
  obtain ⟨_,_,_,w,p⟩ := six h
  have he := hi.exact_of_split hz p.path p.chart p.tie p.cut p.split (w := w)
    (by rw [p.order]; decide) (by rw [p.order]; decide) (by rw [p.order]; decide)
  omega

abbrev inner (k : ℕ) (a : K) (P : Plane K) := focus 1 1 (k*12) (center a P)

namespace Halves
variable (s : Halves (center a P) (center a Q) H z w)
include s

omit [IsAlgClosed K] [CharZero K] in
theorem order : (GD.unitLeading (col H)).rootMultiplicity z = 6 :=
  (GD.unit_order (s.split.col_ne s.tie.bp) z).trans s.first

theorem indices (h : Frame P Q f a b J) :
    ∃ F g T, Expansion 2 3 F ∧ First (F 28 P Q) 98 g ∧
      First (F 16 (inner 2 a P) (inner 3 a Q)) 56 T := by
  have hz := h.roots a rfl
  have hc := h.face.chart hz (by decide)
  obtain ⟨i,hi⟩ := CommonRow.index h.face (z := a) (by rw [hz]; decide) (by rw [hz]; decide)
  obtain ⟨_,j,hij,hj⟩ := hi.split hz .refl hc s.tie s.cut s.split (w := z)
    (by rw [s.first]; decide) (by rw [s.first]; decide)
  have hj' := six_index (hc.child s.tie s.cut s.split z s.first (by decide)) s.order hj
  have hi' : i = 98 := by omega
  subst i
  obtain ⟨F,g,ef,e,l⟩ := hi.witness
  obtain ⟨hm,hd,hp,hq⟩ := s.split.normalized s.tie
  have hh : Column 2 3 16 76 (inner 2 a P) (inner 3 a Q) (GD.unitLeading (col H)) :=
    ⟨by decide,by decide,by decide,hm.ne_zero,
      ⟨z,by rw [s.order]; decide,by rw [s.order,hd]; decide⟩,hp,hq,Cluster.source hc s.tie s.cut⟩
  obtain ⟨j,G,hG⟩ := hh.exists_first ef
  have hh' := (transport (t := 2*3) s.tie.bp (show 1*28 = 1*12+16 by decide) hz hd
    (ef.center e a) hG (ef.focus (by decide) s.tie.first s.tie.second) l (hh.law ef hG)).2 (by decide)
  exact ⟨_,_,_,ef,e,show First _ 56 _ by rwa [show 56 = j by omega]⟩

theorem columns (h : Frame P Q f a b J) : ∃ F U V m g,
    Expansion 2 3 F ∧ f = m^2 ∧ GD.unitLeading (col H) = g^2 ∧
    F 28 P Q = x K^98*U ∧ Reduced 14 37 P U m ∧
    zoom 1 1 (center a U) = x K^30*V ∧ Reduced 8 20 (inner 2 a P) V g := by
  obtain ⟨F,_,_,ef,e,t⟩ := s.indices h
  have hz := h.roots a rfl
  have hc := h.face.chart hz (by decide)
  have hh : Column 2 3 28 135 P Q f :=
    ⟨by decide,by decide,by decide,h.face.monic.ne_zero,
      ⟨a,by rw [hz]; decide,by rw [hz,h.face.degree]; decide⟩,
      ⟨1,one_ne_zero,by rw [map_one,one_mul,h.face.first]⟩,
      ⟨1,one_ne_zero,by rw [map_one,one_mul,h.face.second]⟩,J,h.face.jn,h.face.equation⟩
  obtain ⟨m,U,hf,he,hU⟩ := reduce (d := 14) (n := 37) hh h.face.monic
    (by decide) (by decide) ef e
  obtain ⟨hm,hd,hp,hq⟩ := s.split.normalized s.tie
  have hh' : Column 2 3 16 76 (inner 2 a P) (inner 3 a Q) (GD.unitLeading (col H)) :=
    ⟨by decide,by decide,by decide,hm.ne_zero,
      ⟨z,by rw [s.order]; decide,by rw [s.order,hd]; decide⟩,hp,hq,Cluster.source hc s.tie s.cut⟩
  obtain ⟨g,V,hg,ht,hV⟩ := reduce (d := 8) (n := 20) hh' hm (by decide) (by decide) ef t
  refine ⟨F,U,V,m,g,ef,hf,hg,he,hU,?_,hV⟩
  have hfocus := ef.focus (show 1*28 = 1*12+16 by decide) s.tie.first s.tie.second
  rw [show F 16 _ _ = _ from ht,center,ef.move,he,map_mul,map_pow,subst_x,
    map_mul,map_pow,show zoom 1 1 (x K) = x K by simp [zoom],← mul_assoc,← pow_add] at hfocus
  apply mul_left_cancel₀ (pow_ne_zero 98 (show x K ≠ 0 from MvPolynomial.X_ne_zero _))
  rw [← mul_assoc,← pow_add]
  exact hfocus

end Halves

end J2.TwinTwelve
