module

public import J2.ThreeEightyFour.WheelStage
import J2.Sixfold.Shift
import J2.Poles.NestedSplit
import J2.Cover.Recover
import J2.Local.Terminal

/-! # The two inner triples and the terminal width at each outer root -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Wheel
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G : Plane K} {z w a b J v : K} {f L : K[X]} {i j n : ℕ}

structure Inner (P Q H : Plane K) (T : K[X]) : Prop where
  chart : Chart P Q 3 4 6 7 6
  tie : Tie P Q 3 4 6 1 3
  cut : Cut 3 4 6 7 6 1 3 12 20
  split : Split P Q H 3 4 6 1 3
  orbit : Orbits (GD.unitLeading (col H)) T 3 0
  masses : Opposite.masses T = [1,1]

theorem Stage.parent (h : Stage P Q f L J) (z : K) :
    Cluster.Parent (center z P) 3 6 3 := by
  obtain ⟨w,_,hw,_⟩ := h.orbit.one_class h.masses
  exact Cluster.index (D := 6) (l := [3]) h.monic.ne_zero (by decide : 0 < 3)
    one_ne_zero z (by rw [border_center,h.first,pow_comp,map_one,one_mul])
    (by simp only [List.mem_singleton];rintro _ rfl; exact ⟨w,hw⟩)

theorem Stage.inner (h : Stage P Q f L J) :
    Index 3 4 6 35 P Q f 32 ∧ ∃ (H : Plane K) (T : K[X]), Inner P Q H T := by
  have h₀ := h.orbit.order_zero
  obtain ⟨w,_,hw,_⟩ := h.orbit.one_class h.masses
  obtain ⟨i,hi⟩ := CommonRow.index h.toFace (z := 0) (by omega) (by omega)
  have hh := hi.mem h.toFace (l := [6,3])
    (by simp only [List.mem_cons,List.not_mem_nil,or_false];rintro _ (rfl|rfl)
        · exact ⟨0,h₀⟩
        · exact ⟨w,hw⟩) 2
  rw [show candidates 2 3 4 6 7 [6,3] = [26,32] by decide +kernel] at hh
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hh
  have hc := h.toFace.chart h₀ (by decide)
  have gp : Grid (center 0 P) 5 4 (-270) := by simpa [center] using h.gridP
  have gq : Grid (center 0 Q) 5 4 (-360) := by simpa [center] using h.gridQ
  obtain ⟨U,V,a,b,d,e,path,c,t,u,he⟩ := hc.resolve
  obtain ⟨gp',gq'⟩ := path.grid_both hc gp gq
  rcases he with he|⟨hl,H,sp,hm⟩
  · exact absurd (c.gridEnd t u he gp' gq') (by decide +kernel)
  obtain ⟨T,ho,hs⟩ := Cluster.split c (transfer (h.parent 0) path.border_eq.1) gp' gq' t u hl sp hm
  have hn := (List.mem_filter (p := compatible 3 4 6 i)).mpr
    ⟨hs,hi.compatible_split h₀ path c t u sp hm ho⟩
  rcases hh with rfl|rfl
  · rw [show (live 3 4 6 7 3 5 4 6).filter (compatible 3 4 6 26) = [] by decide +kernel] at hn
    contradiction
  rw [show (live 3 4 6 7 3 5 4 6).filter (compatible 3 4 6 32) = [⟨1,3,12,20,0,[1,1]⟩]
    by decide +kernel,List.mem_singleton,Choice.mk.injEq] at hn
  obtain ⟨rfl,rfl,rfl,rfl,hz,ht⟩ := hn
  obtain ⟨rfl,rfl⟩ := Sixfold.same path t (by decide)
  rw [hz] at ho
  simp only [center,map_zero,add_zero,subst_id] at c t sp
  exact ⟨hi,H,T,c,t,u,sp,ho,ht⟩

def move (z a : K) (P : Plane K) := subst (x K) (shiftY 1 a) (center z P)

theorem Stage.outer (h : Stage P Q f L J) (hz : f.rootMultiplicity z = 3) :
    ∃ a : K, Tie (move z a P) (move z a Q) 3 4 3 7 4 := by
  have hc := h.toFace.chart hz (by decide)
  obtain ⟨U,V,a,b,d,e,path,c,t,u,he|⟨hl,H,sp,hm⟩⟩ := hc.resolve
  · have hh := u.critical_eq he c.bound (by decide)
    obtain ⟨rfl,rfl⟩ := reduced_unique u.ap u.coprime (by decide : Nat.Coprime 7 4) (by omega)
    obtain ⟨a,rfl,rfl⟩ := Sixfold.linear path t (by decide)
    exact ⟨a,t⟩
  obtain ⟨T,ho,hs⟩ := Cluster.split c (transfer (h.parent z) path.border_eq.1)
    (grid_one _) (grid_one _) t u hl sp hm
  have hn := (List.mem_filter (p := compatible 3 4 6 32)).mpr
    ⟨hs,h.inner.1.compatible_split hz path c t u sp hm ho⟩
  rw [show (live 3 4 6 7 3 0 1 3).filter (compatible 3 4 6 32) = [] by decide +kernel] at hn
  contradiction

end J2.ThreeEightyFour.Wheel
