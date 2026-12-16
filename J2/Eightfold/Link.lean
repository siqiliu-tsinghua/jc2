module

public import J2.TwoSixteen.Third
public import J2.Residue.Ceiling
public import J2.Path.SideThird

/-! # Propagating the eightfold third-order pole through one ramified side -/

@[expose] public section
noncomputable section
namespace J2.Eightfold
open Polynomial Residue

variable {K : Type*} [Field K] {P Q H L R : Plane K} {z : K} {A : Polynomial K}
    {M B g m b u v l D c d : ℕ}

variable [CharZero K] [IsAlgClosed K]

theorem link_bounded {l' : ℕ} (h : Branch P Q H z g 2 3 M B 3 1 3 2 8)
    (s : PositiveSide P Q L 2 3 g m b M B u v l D c)
    (hd : 0 < d) (hu : u = v*3+d) (he : D = v*3+d*B)
    (hc : SideVanish K 2 3 D c l' (D+d)) (hl : d*l < D) (hB : 0 < B) (hb : B < b)
    (hm : Mark B (GD.unitLeading (col H)) (z^3))
    (hp : Top (axis 1) P (↑(2*b:ℕ))) (hr : Fraction P Q (2*b) A R)
    (hn : A*slice P (2*b) ≠ 0)
    (hmass : ∀ t : K, t ≠ 0 → (col L).rootMultiplicity t ≤ l') :
    TwoSixteen.Third (slice R (2*b-1)) (A*slice P (2*b)) := by
  exact s.third_order h hd hu he hc hl hB hb (q := 30) (by decide)
    (fun f _ _ t _ hi => earlier f hm t hi)
    (fun f hv ht => ramified_third f hm hv ht) hp hr hn hmass

theorem link (h : Branch P Q H z g 2 3 M B 3 1 3 2 8)
    (s : PositiveSide P Q L 2 3 g m b M B u v l D c)
    (hd : 0 < d) (hu : u = v*3+d) (he : D = v*3+d*B)
    (hc : SideVanish K 2 3 D c l (D+d)) (hl : d*l < D) (hB : 0 < B) (hb : B < b)
    (hm : Mark B (GD.unitLeading (col H)) (z^3))
    (hp : Top (axis 1) P (↑(2*b:ℕ))) (hr : Fraction P Q (2*b) A R)
    (hn : A*slice P (2*b) ≠ 0) :
    TwoSixteen.Third (slice R (2*b-1)) (A*slice P (2*b)) :=
  link_bounded h s hd hu he hc hl hB hb hm hp hr hn (fun _ => s.col_order_le)

theorem exclude_link {q : ℕ} (h : Branch P Q H z g 2 3 M B 3 1 3 2 8)
    (s : PositiveSide P Q L 2 3 g m b M B u v l D c)
    (t : Centered P Q 2 3 m b q)
    (hd : 0 < d) (hu : u = v*3+d) (he : D = v*3+d*B)
    (hc : c*l ≤ D) (hl : d*l < D) (hB : 0 < B) (hb : B < b)
    (hq : m ≤ q+b) (hw : 3*b < m)
    (hm : Mark B (GD.unitLeading (col H)) (z^3)) : False := by
  obtain ⟨T,hT⟩ := t.toNormal.horizontal_data
  have hp : Top (axis 1) P (↑(2*b:ℕ)) := hT.minimal.horizontal hT.left
  have hs : Top (axis 1) Q (↑(3*b:ℕ)) := hT.minimal.horizontal_right hT.right
  obtain ⟨n,R,hr⟩ := fraction hp.bound (by omega) hs.bound
  have hne := hT.top_orders.1
  have ha := pow_ne_zero n hne
  obtain ⟨hn,hord⟩ := link h s hd hu he (SideVanish.light hc) hl hB hb hm hp hr (mul_ne_zero ha hne)
  exact hT.single_strict (hT.only_center t hq) hr ha hn hord (by decide) hw

end J2.Eightfold
