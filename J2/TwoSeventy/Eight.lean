module

public import J2.TwoSeventy.Table
public import J2.Eightfold.Link
public import J2.Eightfold.Direct

/-! # The three octuple crossings at degree 270 -/

@[expose] public section
noncomputable section
namespace J2.TwoSeventy
open Polynomial Residue Eightfold Sieve

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H T L : Plane K} {z a : K} {A b M B m g u v l D c d : ℕ}

/-- The endpoint of the last side need not exhaust the horizontal row. -/
theorem strict_link (h : Branch P Q H z g 2 3 M B 3 1 3 2 8)
    (s : PositiveSide P Q L 2 3 g m b M B u v l D c)
    (t : Centered P Q 2 3 A b m)
    (hd : 0 < d) (hu : u = v*3+d) (he : D = v*3+d*B)
    (hc : c*l ≤ D) (hl : d*l < D) (hB : 0 < B) (hb : B < b)
    (hq : A ≤ m+b) (hw : 3*b < A)
    (hm : Mark B (GD.unitLeading (col H)) (z^3)) : False := by
  obtain ⟨T,hT⟩ := t.toNormal.horizontal_data
  have hp := hT.minimal.horizontal hT.left
  have hs := hT.minimal.horizontal_right hT.right
  obtain ⟨n,R,hr⟩ := fraction hp.bound (by omega) hs.bound
  have hne := hT.top_orders.1
  have ha := pow_ne_zero n hne
  obtain ⟨hn,hord⟩ := link h s hd hu he (SideVanish.light hc) hl hB hb hm hp hr (mul_ne_zero ha hne)
  exact hT.single_strict (hT.only_center t hq) hr ha hn hord (by decide) hw

theorem second (g : Routed P Q H z 2 3 72 18 33 12 3 1 3 2 8
    ⟨60,6,[(⟨60,18,9,2,6⟩,[3])]⟩) : False := by
  obtain ⟨_,_,h⟩ := g.legs
  obtain ⟨L,l,s⟩ := h.head.realize
  have hh : 18 = 12+2*l := s.rise
  have ht : l = 3 := by omega
  subst l
  exact strict_link g.toBranch s g.centered (d := 3) (by decide) rfl rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (mark g.toBranch (by decide) (by decide) (by decide +kernel))

theorem fourth (g : Routed P Q H z 2 3 72 18 42 15 3 1 3 2 8
    ⟨54,6,[(⟨54,18,4,1,6⟩,[3])]⟩) : False := by
  obtain ⟨_,_,h⟩ := g.legs
  obtain ⟨L,l,s⟩ := h.head.realize
  have hh : 18 = 15+1*l := s.rise
  have ht : l = 3 := by omega
  subst l
  exact strict_link g.toBranch s g.centered (d := 1) (by decide) rfl rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (mark g.toBranch (by decide) (by decide) (by decide +kernel))

theorem third (g : Routed P Q H z 2 3 75 15 42 15 3 1 3 2 8 ⟨42,3,[]⟩) : False := by
  obtain ⟨T,h⟩ := g.centered.toNormal.horizontal_data
  have ho : (row T).rootMultiplicity 0 = 42 := h.order_zero g.centered
  have hc : ∀ t : K, t ≠ 0 → (row T).rootMultiplicity t ≤ 15 := by
    intro t ht
    by_contra! hn
    obtain ⟨_,_,x,y,u,v,D,c,k,path,_,he,hm⟩ := h.site hn (lo := 270) (hi := 272)
      (by decide) (by decide)
    have hs : (sites (afterNine 270 272) 2 3 75 15).all
        (fun t => decide (33 < t.2.endpoint)) = true := by
      rw [to272]; decide +kernel
    have hl : 33 < path.endpoint := by
      refine of_decide_eq_true (List.all_eq_true.mp hs (Edge.mk x y u v D c k,path) ?_)
      obtain ⟨u,hu,hu'⟩ := List.mem_map.mp hm
      obtain ⟨hu,hv⟩ := List.mem_filter.mp hu
      have h₁ := (of_decide_eq_true hv).2.2.2
      refine List.mem_map.mpr ⟨u,List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hu,?_⟩,hv⟩,hu'⟩
      simp [Track.nine,nineRow,h₁]
    have := Cover.two_orders h.ne ht
    rw [h.degree,ho,← he] at this
    omega
  have hp := h.minimal.horizontal h.left
  have hq := h.minimal.horizontal_right h.right
  obtain ⟨n,R,hr⟩ := fraction hp.bound (by decide) hq.bound
  have ha := pow_ne_zero n h.top_orders.1
  have hm := mark g.toBranch (by decide) (by decide) (by decide +kernel)
  obtain ⟨hn,hord⟩ := direct g.toBranch hm hp hr (mul_ne_zero ha h.top_orders.1)
  exact h.single_strict hc hr ha hn hord (by decide) (by decide)

end J2.TwoSeventy
