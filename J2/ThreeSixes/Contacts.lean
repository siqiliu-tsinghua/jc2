module

public import J2.ThreeSixes.Frame
public import J2.FourSix.Terminal

/-! # Exact square approximation order at a sixfold point -/

@[expose] public section
noncomputable section
namespace J2.ThreeSixes
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] {P Q R U V W A B H S T G E L : Plane K}
    {f g p q : K[X]} {z w t d a b c j J : K} {i k m n l : ℕ}
    {F : ℕ → Plane K → Plane K → Plane K}

variable [IsAlgClosed K]

theorem degree (h : OneFifty.Heavy P Q w)
    (hr : PowerRow 2 (OneFifty.child P) i g) (hi : i ≤ 18) :
    4 ≤ g.natDegree ∧ (i < 18 → 6 ≤ g.natDegree) := by
  obtain ⟨_,_,p,hp,tp⟩ := OneFifty.terminal_chart h.pos
  obtain ⟨_,_,n,hn,tn⟩ := OneFifty.terminal_chart h.neg
  have := (p.powerContact hp.first tp.first).order hr (by decide) (by decide) (by decide)
  have := (n.powerContact hn.first tn.first).order hr (by decide) (by decide) (by decide)
  have hs : w ≠ -w := fun he => h.nz (by linear_combination (1/2)*he)
  have := Cover.two_orders hr.nz hs
  omega

theorem heavy (hc : Chart (center w P) (center w Q) 2 3 10 4 6)
    (hr : PowerRow 2 P i g) (hi : i < 13) : 6 ≤ g.rootMultiplicity w := by
  obtain ⟨U,V,t,path,h⟩ := OneFifty.resolve hc
  have e := path.powerContact (n := 2) h.chart.first h.tie.first
  rcases e.order hr (by decide) (by decide) (by decide) with hh|hh
  · exact hh
  by_contra! ht
  obtain ⟨p,hp,hp'⟩ := h.square
  obtain ⟨u,L,hu,hl,he⟩ := e.descend hr (by decide) (by decide) (by decide) (by omega) hp hp'
  have := degree h hu (by omega)
  omega

theorem short (hc : Chart (center w P) (center w Q) 2 3 10 4 6) :
    ¬ x K^14 ∣ P-S^2 := by
  intro hd
  obtain ⟨U,V,t,path,h⟩ := OneFifty.resolve hc
  obtain ⟨T,hT⟩ := path.power hd
  obtain ⟨p,hp,hp'⟩ := h.square
  have hl : ∃ W, x K^19 ∣ OneFifty.child U-W^2 := by
    refine Approx.focus_lift (m := 6) (a := 1) (b := 2) (n := 2) (q := 14) (l := 19)
      (S := T) (P := U) (by decide) (by decide) h.chart.first h.tie.first h.tie.bp
      (by decide) hp hp' hT ?_
    intro u L hu hL
    by_contra! ht
    have := degree h hu (by omega)
    omega
  obtain ⟨W,hW⟩ := hl
  obtain ⟨A,B,ps,g,t⟩ := OneFifty.terminal_chart h.pos
  obtain ⟨R,hR⟩ := ps.power hW
  exact FourSix.terminal g t hR

theorem light (h : Face 2 3 10 4 20 P Q f J) (hz : f.rootMultiplicity w = 2)
    (hr : PowerRow 2 P i g) (hi : i ≤ 13) : 2 ≤ g.rootMultiplicity w := by
  have hp : Starts (center w P) 4 := row_center_starts
    (h.first.trans_ne (pow_ne_zero _ h.monic.ne_zero)) (by
      rw [h.first,order_pow h.monic.ne_zero,hz])
  obtain ⟨U,path,hs,hb⟩ := GD.light_lower (E := 20) (F := 30) (c := 4)
    hp (by decide) (by decide) (h.centered w) h.jn (by decide +kernel)
  have e : PowerContact 2 P w 4 5 1 U :=
    path.powerContact hs (weaken hb (by decide) (by decide))
  have := e.order (m := 2) hr (by decide) (by decide) (by decide)
  omega

end J2.ThreeSixes
