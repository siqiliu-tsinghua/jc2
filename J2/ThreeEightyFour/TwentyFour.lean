module

public import J2.ThreeEightyFour.Table
public import J2.ThreeEightyFour.Twins
public import J2.CommonRow.Lower
public import J2.Residue.Multiplier
import J2.Residue.LevelZero
import J2.Residue.Select
import J2.Residue.Descend
import J2.Path.SingleOrbit
import J2.Cover.Full

/-! # The first weighted residue of the twentyfold pole of (256,384) -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour
open Residue Poles Cluster CommonRow

variable {K : Type*} [Field K]
    {P Q H U V W T : Plane K} {z w a b α J : K} {f L : Polynomial K}

namespace Twins

open MvPolynomial in
def weight (z α : K) := y K-C z-C α*x K

open MvPolynomial in
theorem weight_bound (z α : K) : Bound (dir 1 1) (weight z α) (↑(1:ℕ)) :=
  ((bound_y _ _).sub ((bound_C _ _).mono (by decide))).sub ((bound_x _ _).C_mul _)

open MvPolynomial in
theorem test_weight (z α : K) (T : Plane K) :
    test 3 2 z α (zoom 3 2 T) (weight z α) = x K^3*(y K+x K*zoom 3 2 T) := by
  simp only [test,weight,map_mul,map_sub,subst_y,subst_x,subst_C]
  ring

open MvPolynomial in
theorem character (hq : Cover.Character 1 2 0 Q) (T : Plane K) :
    Cover.Character 1 2 1 ((y K+x K*zoom 3 2 T)*Q) := by
  intro t ht
  have hn : t ≠ 0 := by intro h; simp [h] at ht
  have hq' := hq t ht
  simp only [dilate,pow_zero,pow_one,inv_one,map_one,one_mul] at hq'
  have hz : subst (C t*x K) (C t*y K) (zoom 3 2 T) = zoom 3 2 T := by
    simp only [zoom,subst_subst,map_pow,map_mul,subst_x,subst_y,mul_pow]
    rw [← map_pow,ht,map_one,one_mul]
    congr 2
    rw [← map_pow,show t^3 = t by rw [pow_succ,ht,one_mul]]
    have he : (C t : Plane K)^2 = 1 := by rw [← map_pow,ht,map_one]
    linear_combination (x K^3*y K)*he
  simp only [dilate,pow_one,map_mul,map_add,subst_y,subst_x,hz,hq']
  have ht' : (C t⁻¹ : Plane K)*C t = 1 := by rw [← map_mul,inv_mul_cancel₀ hn,map_one]
  linear_combination ((y K+x K*zoom 3 2 T)*Q)*ht'

variable [CharZero K] [IsAlgClosed K]

omit [CharZero K] [IsAlgClosed K] in
theorem weight_head (T : Plane K) : border (y K+x K*zoom 3 2 T) = Polynomial.X := by
  rw [map_add,map_mul,border_x,border_y,zero_mul,add_zero]

omit [IsAlgClosed K] in
theorem child_focus {r s D c k p q d e m : ℕ} (h : Chart U V r s D c k)
    (t : Tie U V r s k p q) (u : Cut r s D c k p q d e) (sp : Split U V H r s k p q)
    (hz : (col H).rootMultiplicity z = m) (hl : d < e*m) :
    Chart (center z (focus p q (r*k) U)) (center z (focus p q (s*k) V)) r s d e m :=
  h.child t u sp z hz hl

theorem read_pair
    (h₁ : Cover.Character 1 2 0 P) (h₂ : Cover.Character 1 2 0 Q)
    (h₃ : Source P Q (2*4) (3*4) (↑(3:ℕ)))
    (hf : f.Monic) (hd : f.natDegree = 20) (ha : a ≠ 0) (hb : border P = Polynomial.C a*f^2)
    (ho : Orbits f L 2 0) (hl : Opposite.masses L = [7,1,1,1])
    (hw : AtIndex P ((y K+x K*zoom 3 2 T)*Q) 40 32 4 0)
    (hc : ∀ z, f.rootMultiplicity z = 7 → Chart (center z P) (center z Q) 2 3 4 3 7) :
    False := by
  obtain ⟨z,hz,hp,hn,hs⟩ := pair ho hl hd
  have hv := conjugate hw h₁ (character h₂ T) h₃ hf hd ha hb hz hp hn hs
  exact impossible (hc z hp) hv (weight_head T) hf hd ha hb hz hp

theorem split_conflict (h : Chart U V 2 3 32 3 20) (t : Tie U V 2 3 20 3 2)
    (c : Cut 2 3 32 3 20 3 2 4 3) (s : Split U V H 2 3 20 3 2)
    (ho : Orbits (GD.unitLeading (col H)) L 2 0) (hl : Opposite.masses L = [7,1,1,1])
    (hw : AtIndex (focus 3 2 (2*20) U) ((y K+x K*zoom 3 2 T)*focus 3 2 (3*20) V) 40 32 4 0) :
    False := by
  obtain ⟨hf,hd,⟨a,ha,hb⟩,_⟩ := s.normalized t
  have hu := t.first.focus_character_of_dvd (u := 1) (E := 0) t.bp (by decide) (by decide)
  have hq := t.second.focus_character_of_dvd (u := 1) (E := 0) t.bp (by decide) (by decide)
  refine read_pair (P := focus 3 2 (2*20) U) (Q := focus 3 2 (3*20) V)
    hu hq (h.focus_source t c) hf hd ha hb ho hl hw ?_
  intro z hp
  have hz' := (GD.unit_order (s.col_ne t.bp) z).symm.trans hp
  exact child_focus h t c s hz' (by decide)

theorem local_weight (h : Face 2 3 32 3 32 P Q f J)
    (hp : Level (dir 1 1) P 64) (hq : Level (dir 1 1) Q 96)
    (hz : f.rootMultiplicity z = 20) (hl : ∀ t, t ≠ z → f.rootMultiplicity t ≤ 10)
    (α : K) : Value (center z P) (center z (weight z α*Q)) 40 400 35 0 := by
  have hd : (border P).natDegree = 64 := by rw [h.first,Polynomial.natDegree_pow,h.degree]
  have hm : (border P).Monic := by rw [h.first]; exact h.monic.pow 2
  have hw : Level (dir 1 1) (weight z α*Q) 97 := ((weight_bound z α).mul hq).mono (by decide)
  have hv : AtIndex P (weight z α*Q) 64 400 35 0 :=
    above_level hp hw hm.ne_zero hd (by decide) (by decide) (by decide)
  obtain ⟨B,R,hr,he⟩ := hv
  have hb := hr.border_of_degree (by decide) hm hd (one_ne_zero (α := K)) (by simp)
  rw [← he]
  refine hr.select_power (by rw [hb,h.first,order_pow h.monic.ne_zero,hz]) (by decide)
    (by decide) (by decide) (h.source.multiple _) ?_
  intro t ht _
  rw [hb,h.first,order_pow h.monic.ne_zero]
  have := hl t ht
  constructor <;> omega

set_option maxHeartbeats 1200000 in
theorem column (h : Face 2 3 32 3 32 P Q f J)
    (hp : Level (dir 1 1) P 64) (hq : Level (dir 1 1) Q 96)
    (hz : f.rootMultiplicity z = 20) (hl : ∀ t, t ≠ z → f.rootMultiplicity t ≤ 10) : False := by
  have hc := h.chart hz (by decide)
  obtain ⟨U,V,i,j,d,e,path,h',t,c,he|⟨hlt,H,g,hm⟩⟩ := hc.resolve
  · exact absurd (h'.gridEnd t c he (grid_one _) (grid_one _)) (by decide +kernel)
  obtain ⟨L,ho,hL⟩ := Cluster.split h' (transfer hc.parent_index path.border_eq.1)
    (grid_one _) (grid_one _) t c hlt g hm
  rw [show live 2 3 32 3 20 0 1 20 = [⟨3,2,4,3,0,[7,1,1,1]⟩] by decide +kernel,
    List.mem_singleton,Choice.mk.injEq] at hL
  obtain ⟨rfl,rfl,rfl,rfl,h₀,hl'⟩ := hL
  rw [h₀] at ho
  obtain ⟨α,T,hh⟩ := path.carry
  exact split_conflict h' t c g ho hl' (hh.descend (local_weight h hp hq hz hl α)
    (by decide) t.ap t.bp t.first t.second (test_weight z α T) rfl (by decide))

end Twins

theorem track24 [CharZero K] [IsAlgClosed K] (g : Routed P Q H z 2 3 96 32 96 32 4 1 32 3 20 ⟨96,32,[]⟩) : False := by
  have h := g.toBranch
  obtain ⟨hz,hl⟩ := h.single_orbit (l := 10) (by decide) (by decide +kernel)
  obtain ⟨a,b,J,_,_,t⟩ := Cover.face_coordinates h
  obtain ⟨i,hi⟩ := CommonRow.index t (z := z^4) (by omega) (by omega)
  have he : Exterior 2 3 32 3 32 i 1 _ _ _ J :=
    ⟨t,hi,rfl,by decide,⟨z^4,by omega,by omega⟩,by intro j _ hc _; omega⟩
  have hp := (Cover.level (u := 4) (v := 1) (B := 32) (D := 32) (γ := 5) rfl rfl h.degrees.left h.leading_left.bound).C_mul a
  obtain ⟨U,V,u,_,hu,hv⟩ := he.lower (fun _ _ => True) (by intros; trivial) trivial (by decide) hp
  exact Twins.column u.toFace hu hv hz hl

end J2.ThreeEightyFour
