module

public import J2.EightOrbits.Read
import J2.EightCycles.Stage

/-! # The twenty-fourfold root with an exterior mass of nine -/

@[expose] public section
noncomputable section
namespace J2.EightOrbits
open Polynomial Residue Poles Cluster CommonRow Opposite GD EightCycles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V H G R S T : Plane K} {f L A B : K[X]} {z w a b c J v : K} {i j k n m l N : ℕ}

open scoped Classical

theorem exclude (h : Chart P Q 2 3 33 3 24) (t : Tie P Q 2 3 24 4 3)
    (u : Cut 2 3 33 3 24 4 3 3 5) (g : Split P Q H 2 3 24 4 3)
    (ho : Orbits (unitLeading (col H)) L 3 0) (hl : masses L = [1,1,1,1,1,1,1,1])
    (hv : AtIndex (focus 4 3 48 P) (focus 4 3 72 Q) 48 120 5 0) : False := by
  obtain ⟨hm,hd,⟨α,ha,hp⟩,⟨β,hb,hq⟩⟩ := g.normalized t
  obtain ⟨w,hs,hw⟩ := hv.root_sum (r := 2) (m := 24) hp ha hm hd (by decide) (by decide)
    (by omega)
  let F := unitLeading (col H)
  have hw' (z : K) (hz : z ∈ F.roots.toFinset) :
      Value (center z (focus 4 3 48 P)) (center z (focus 4 3 72 Q)) 2 120 (5) (w z) := by
    have hv' := hw z ((mem_roots hm.ne_zero).mp (Multiset.mem_toFinset.mp hz))
    rw [(unit_order ho hl hz).2] at hv'
    exact hv'
  have hc (z : K) (hz : z ∈ F.roots.toFinset) :=
    h.child t u g z ((GD.unit_order (g.col_ne t.bp) z).symm.trans
      (unit_order ho hl hz).2) (by decide)
  obtain ⟨J,hJ,hj⟩ := Cluster.source h t u
  obtain ⟨S,hS,_⟩ := h.clock t u g
  have cp := t.first.focus_character (u := 2) t.bp (by decide) (by decide)
  have cq := t.second.focus_character (u := 2) t.bp (by decide) (by decide)
  have hn : 6*α^3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ ha)
  refine EightCycles.impossible (GD.unit_clock hS) ho hm hl
    (show J/↑(1:ℕ)*β/(6*α^3) ≠ 0 from
      div_ne_zero (mul_ne_zero (div_ne_zero hJ (by norm_num)) hb) hn) hs ?_ ?_
  · intro z hz y hy hy'
    exact Cover.agree cp cq (by decide) (by decide : 2*2 ≡ 1 [MOD 3])
      (by decide) (by decide) (by decide) (unit_order ho hl hz).1 hy' (hw' z hz) (hw' y hy)
  intro z hz
  have he := (hc z hz).simple_square (d := 1) hp hq hj (unit_order ho hl hz).2
    (by decide +kernel) (by decide) rfl rfl (by decide) (by decide) (hw' z hz)
  apply (eq_div_iff hn).mpr
  linear_combination he

theorem Sheet.impossible (h : Sheet P Q f J z) : False := by
  have hp : Parent (center z P) 2 33 3 :=
    Cluster.index (D := 33) (l := [9]) h.monic.ne_zero (by decide : 0 < 2)
      one_ne_zero z (by rw [border_center,h.first,pow_comp,map_one,one_mul])
      (by simp only [List.mem_singleton]; rintro _ rfl; exact ⟨0,h.small⟩)
  obtain ⟨U,V,H,p,q,d,e,L,path,g,t,u,sp,ho,hl⟩ :=
    h.index.choices h.large (h.toFace.chart h.large (by decide)) hp (by decide +kernel)
  rw [show (live 2 3 33 3 3 0 1 24).filter (compatible 2 3 33 110) =
    [⟨4,3,3,5,0,[1,1,1,1,1,1,1,1]⟩] by decide +kernel,List.mem_singleton,Choice.mk.injEq] at hl
  obtain ⟨rfl,rfl,rfl,rfl,h₀,hL⟩ := hl
  rw [h₀] at ho
  obtain ⟨W,_,hm⟩ := h.read path t
  exact exclude g t u sp ho hL (by simpa using hm 0 (by decide))

end J2.EightOrbits
