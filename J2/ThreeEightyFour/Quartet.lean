module

public import J2.ThreeEightyFour.Origin
import J2.ThreeQuartets.Moment
public import J2.CommonRow.Compatible
public import J2.Residue.WeightDescend
public import J2.Residue.Linear
public import J2.Poles.GroupMoments
public import J2.Cover.Orbit

/-! # The common index filters out the nonintegral quartet -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Quartets
open Polynomial Residue Poles Cluster CommonRow Opposite

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V T W G : Plane K} {J u v w p q z a b : K}
    {f g L : K[X]} {D c m n i j l N : ℕ}

theorem at_integral (h : Chart U V 3 4 24 8 4) (t : Tie U V 3 4 4 5 1)
    (c : Cut 3 4 24 8 4 5 1 4 3) (s : Split U V H 3 4 4 5 1)
    (hz : (col H).rootMultiplicity a = 3)
    (path : Shifts 3 4 8 4 (center z P) (center z Q) U V)
    (hv : Value (center z P) (center z Q) 12 400 30 v)
    (hw : Value (center z P) (center z (y K*Q)) 12 400 30 w) : w = z*v := by
  by_contra he
  obtain ⟨α,T,hh⟩ := path.carry
  obtain ⟨S,hs⟩ := ThreeQuartets.factor (zoom 5 1 T) 5 1 z α (by decide)
  obtain ⟨x,q,m,hq,hp,ho,hu⟩ := hh.weight_child (ThreeQuartets.residual hv hw) (sub_ne_zero.mpr he)
    h.rp h.kp t s hs (j := 4) (M := 100) rfl (by decide) (by decide)
  by_cases ha : x = a
  · subst x
    rw [hz] at ho
    subst m
    exact hq (weight_early (h.child t c s a hz (by decide)) (a := 5) (b := 4)
      (by decide +kernel) (by decide) (by decide) (by decide) (by decide) hu)
  have hh := Cover.two_orders (s.col_ne t.bp) ha
  rw [hz,ho,s.degree t.bp] at hh
  have hm : m = 1 := by omega
  rw [hm] at hu
  obtain ⟨B,R,hr,hb,hr'⟩ := hu
  have hv := hr.power_weight (by decide) hb (by decide) (hr'.trans_ne hq)
    (((h.focus_source t c).multiple S).centered x) (by decide)
  norm_num at hv

theorem choices : (live 3 4 24 8 4 0 1 4).filter (compatible 3 4 24 150) = [
    ⟨5,1,4,3,3,[1]⟩,⟨5,1,4,3,1,[3]⟩,⟨5,1,4,3,0,[3,1]⟩] :=
  by decide +kernel

theorem point (h : Exterior 3 4 24 8 12 150 2 P Q f J) (hz : f.rootMultiplicity z = 4)
    (hv : Value (center z P) (center z Q) 12 400 30 v)
    (hw : Value (center z Q) ((center z P)^3) 16 400 125 w)
    (hu : Value (center z P) (center z (y K*Q)) 12 400 30 u) :
    u = z*v ∧ TwinLaw J v w := by
  obtain ⟨A,he,ha⟩ := order_factor h.monic.ne_zero z
  rw [hz] at he
  have hh := h.toFace.chart hz (by decide)
  obtain ⟨U,V,H,i,j,d,e,L,path,g,t,c,s,ho,hl⟩ := h.index.choices hz hh hh.parent_index
    (by decide +kernel)
  rw [choices] at hl
  simp only [List.mem_cons,Choice.mk.injEq,List.not_mem_nil,or_false] at hl
  rcases hl with ⟨rfl,rfl,rfl,rfl,h₀,_⟩ | ⟨rfl,rfl,rfl,rfl,_,h₃⟩ |
    ⟨rfl,rfl,rfl,rfl,_,h₃⟩
  all_goals
    have hs := s.col_ne t.bp
    have hx : ∃ a : K, (col H).rootMultiplicity a = 3 := by
      first
      | exact ⟨0,h₀⟩
      | obtain ⟨x,_,hx⟩ := Cluster.realize hs ho (show 3 ∈ masses L by simp [h₃])
        exact ⟨x,hx⟩
    obtain ⟨x,hx⟩ := hx
    obtain ⟨α,β,_,_,hf,hg⟩ := s.powers
    have hp : border (focus 5 1 12 U) = C α*(col H)^3 := by
      rw [focus,t.first.border_reindex]
      change col (front _ _ _ _) = _
      rw [hf,map_mul,col_C,map_pow]
    have hq : border (focus 5 1 16 V) = C β*(col H)^4 := by
      rw [focus,t.second.border_reindex]
      change col (front _ _ _ _) = _
      rw [hg,map_mul,col_C,map_pow]
    refine ⟨at_integral g t c s hx path hv hu,?_⟩
    exact integral t.first t.second hs (s.degree t.bp) hx hp hq ha
      (by rw [path.border_eq.1]; exact centered_top h.first he)
      (by rw [path.border_eq.2]; exact centered_top h.second he)
      h.jn (path.keep (h.toFace.centered z))
      (hv.shifts (by decide) path) (hw.power_path (by decide) path)

end J2.ThreeEightyFour.Quartets
