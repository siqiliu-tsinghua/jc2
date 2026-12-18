module

public import J2.ThreeSixty.Table
public import J2.SeventeenLink.Read
public import J2.Path.SideOrbits
public import J2.TallSeventeen.End
public import J2.Path.RowSite
public import J2.Residue.Ceiling

/-! # Seventeenfold poles with a short column or an integral intermediate side -/

@[expose] public section
noncomputable section
namespace J2.ThreeSixty
open Polynomial Residue Poles
open scoped Classical

open Sieve SeventeenLink
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R : Plane K} {z J : K} {f : K[X]}

theorem shortSeventeen (g : Routed P Q H z 2 3 96 24 66 24 3 1 6 2 17 ⟨66,3,[]⟩) : False := by
  obtain ⟨T,h⟩ := g.centered.toNormal.horizontal_data
  have light (t : K) (ht : t ≠ 0) : (row T).rootMultiplicity t ≤ 24 := by
    by_contra! hm
    obtain ⟨_,_,_,_,_,_,_,_,_,path,_,he,hp⟩ :=
      h.row_site g.centered (by decide) hm (lo := 360) (hi := 360) (by decide) (by decide)
    have hs : (rowSites (afterNine 360 360) 2 3 96 24 66).all
        (fun x => decide (30 < x.2.endpoint)) = true := by rw [to360]; decide +kernel
    have hl := of_decide_eq_true (List.all_eq_true.mp hs _ hp)
    have hh := Cover.two_orders h.ne ht
    rw [h.order_zero g.centered,h.degree] at hh
    change 30 < path.endpoint at hl
    change (row T).rootMultiplicity t + 66 ≤ 96 at hh
    omega
  have hp := h.minimal.horizontal h.left
  have hq := h.minimal.horizontal_right h.right
  obtain ⟨n,R,hr⟩ := fraction hp.bound (by decide) hq.bound
  have ha := pow_ne_zero n h.top_orders.1
  obtain ⟨hn,hord⟩ := TwoFiftyTwo.marked_order g.toBranch (by decide)
    (by unfold TwoFiftyTwo.seventeenCorners; decide +kernel) hp hr (mul_ne_zero ha h.top_orders.1)
  exact h.single_strict light hr ha hn hord (by decide) (by decide)

theorem twinSeventeen (g : Routed P Q H z 2 3 90 30 66 24 3 1 6 2 17 ⟨90,30,[(⟨90,30,4,1,30⟩,[3, 3])]⟩) : False := by
  obtain ⟨_,_,hs⟩ := g.legs
  obtain ⟨L,l,F,s,ho,hl⟩ := hs.head.orbits
  have hh : 30 = 24+1*l := s.rise
  obtain rfl : l = 6 := by omega
  change PositiveSide P Q L 2 3 120 90 30 66 24 4 1 6 30 3 at s
  obtain ⟨U,V,P',Q',f,J,h,t,_,hu⟩ := connect (d := 1) g.toBranch s g.centered rfl
    (by decide) (by decide) (by unfold TwoFiftyTwo.seventeenCorners; decide +kernel)
    (by decide) rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
  obtain ⟨M,ht⟩ := Marked.table t
  obtain ⟨_,_,_,a⟩ := t.site
  have hw (x : K) (hx : x ≠ 0) : (border U).rootMultiplicity x ≤ 6 := by
    rw [hu,← GD.unit_order s.col_ne,ho.order hx]
    by_contra! hn
    change 6 < 2*F.rootMultiplicity (x^1) at hn
    have hmem := (Opposite.masses_mem F).mpr ⟨_,(GD.root_mem ho.ne).mpr
      (by omega : 0 < F.rootMultiplicity (x^1)),rfl⟩
    rw [hl] at hmem
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at hmem
    omega
  exact (ht.nonzero a).2 (Marked.zero t ht (by decide)
    (h.read_bounded (k := 35) hw (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) rfl (by decide)))

theorem tallSeventeen (g : Routed P Q H z 2 3 90 30 75 27 3 1 6 2 17 ⟨90,15,[(⟨90,30,5,1,15⟩,[3])]⟩) : False := by
  obtain ⟨_,_,hs⟩ := g.legs
  obtain ⟨L,l,s⟩ := hs.head.realize
  have hh : 30 = 27+1*l := s.rise
  obtain rfl : l = 3 := by omega
  change PositiveSide P Q L 2 3 120 90 30 75 27 5 1 3 60 4 at s
  obtain ⟨U,V,P',Q',f,J,h,t,_,_⟩ := connect (d := 2) g.toBranch s g.centered rfl
    (by decide) (by decide) (by unfold TwoFiftyTwo.seventeenCorners; decide +kernel)
    (by decide) rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
  obtain ⟨M,ht⟩ := Marked.table t
  obtain ⟨_,_,_,a⟩ := t.site
  obtain ⟨B,b⟩ := LongSeventeen.tail t
  obtain ⟨hv,hw⟩ := LongSeventeen.flat_coeff t b a ht
    (Marked.zero t ht (by decide) (h.read (k := 67) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide)))
    (Marked.zero t ht (by decide) (h.read (k := 65) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide)))
    (Marked.zero t ht (by decide) (h.read (k := 72) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide)))
  obtain ⟨D,L,G,_,_,hd,hl,hm,hs,hB,he,_⟩ := LongSeventeen.split_clock t b
  rw [hB] at hv hw
  exact (TallSeventeen.normalize hd hl he hv hw).impossible hm (by omega)

end J2.ThreeSixty
