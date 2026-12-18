module

public import J2.Nine375.Grid

/-! # The central quadruple at relative depth six fifths -/

@[expose] public section
noncomputable section
namespace J2.Nine375
open Polynomial Residue Poles
open scoped Classical

open Cluster
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H U V W G : Plane K} {z a b v J : K} {f L : K[X]} {i p w N : ℕ}

theorem central_four (h : Face 4 5 21 14 9 P Q f J)
    (ho : Orbits f L 5 4) (hl : Opposite.masses L = [1])
    (hp : Grid (center 0 P) 6 5 (-216)) (hq : Grid (center 0 Q) 6 5 (-270))
    (hv : AtIndex P Q 36 320 25 0) : False := by
  obtain ⟨B,R,ht,he⟩ := hv
  have hb := ht.border_of_degree (by decide) (h.monic.pow 4) (by rw [natDegree_pow,h.degree])
    one_ne_zero (by rw [map_one,one_mul,h.first])
  have hz := ho.order_zero
  have hv' := ht.select (i := 25) (z := 0) (k := 16)
    (by rw [hb,order_pow h.monic.ne_zero,hz]) (by decide) (by decide) (by decide) h.source (by
      intro z hh _
      rw [hb,order_pow h.monic.ne_zero]
      have := light ho hl z hh
      constructor <;> omega)
  rw [he] at hv'
  have g := h.chart hz (by decide)
  obtain ⟨w,_,hw,_⟩ := ho.one_class hl
  have hn : Parent (center 0 P) 4 21 1 :=
    parent_of_order (by decide) h.monic.ne_zero h.first (w := w) (by rw [hw]) _
  obtain ⟨U,V,path,g',t⟩ := g.forced_grid hn hp hq
    (by decide +kernel) (by decide : Nat.Coprime 5 1) rfl
  obtain ⟨G,hG,_⟩ := order_factor h.monic.ne_zero 0
  rw [hz] at hG
  have h' := t.endForm g' path h.first h.second (h.centered 0) hG (d := 1) rfl (by decide) rfl
  obtain ⟨hp',hq'⟩ := path.grid_both g hp hq
  have hf := sharpen (d := 5) t hp' hq' (by decide) (by intro q hq; omega) h'
  obtain ⟨M,hd,hr,hdiv⟩ := (hv'.shifts (by decide) path).leading
    (by decide) t.ap t.bp t.first t.second rfl (by decide) hf.da
  exact GD.four_residue hf (by norm_num [h.jn]) hd hdiv (hr.trans (zero_mul _))

theorem sixths (h : Chart P Q 4 5 15 4 9) (t : Tie P Q 4 5 9 6 5)
    (c : Cut 4 5 15 4 9 6 5 21 14) (s : Split P Q H 4 5 9 6 5)
    (ho : Orbits (GD.unitLeading (col H)) L 5 4) (hl : Opposite.masses L = [1])
    (hv : Tests P Q) : False := by
  obtain ⟨a,b,J,ha,_,g⟩ := normalized_child h t c s
  exact central_four g ho hl (focus_grid t.first a) (focus_grid t.second b)
    ((hv.first.next (j := 25) (M := 320) (by decide) t.ap t.bp
      t.first t.second (by decide) (by decide)).scale_zero ha b)

end J2.Nine375
