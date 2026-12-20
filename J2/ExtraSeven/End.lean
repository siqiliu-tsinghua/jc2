module

public import J2.ExtraSeven.Normalize
public import J2.MomentOrder.LowerCorner
public import J2.Poles.PrincipalPlace

/-! # The extra mass-four horizontal root and the first weighted moment -/

@[expose] public section
noncomputable section
namespace J2.ExtraSeven
open Polynomial Residue Poles Moment DoubleSeven TwoTwentyEight

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q B H U V Z : Plane K} {f W G : K[X]} {J z b : K} {i j : ℕ}

theorem masses {g : ℕ} (h : Branch P Q H z g 2 3 76 20 4 1 4 3 7) :
    (GD.unitLeading (col H)).rootMultiplicity (z^4) = 7 ∧
    ∀ t : K, (GD.unitLeading (col H)).rootMultiplicity t ≤ 1 ∨
      (GD.unitLeading (col H)).rootMultiplicity t = 7 := by
  obtain ⟨L,κ,ho,hz⟩ := h.positions
  have hh := h.column_positions ho
  have hc : ((Sieve.Edge.mk 76 20 4 1 4 3 7).corners 2 3).all (fun t =>
      t.2.all fun i => decide (i ≤ 1 ∨ i = 7)) = true := by decide +kernel
  have hp := List.all_eq_true.mp hc _ (h.corners ho hz)
  refine ⟨by rw [hh.order (pow_ne_zero 4 h.root_ne),pow_one,hz],?_⟩
  intro t
  by_cases he : t = 0
  · subst t
    have hn := (Cover.positive_zero h).2
    omega
  rw [hh.order he,pow_one]
  by_cases hl : L.rootMultiplicity t ≤ 1
  · exact Or.inl hl
  have hm := (Opposite.masses_mem L).mpr ⟨t,(GD.root_mem hh.ne).mpr (by omega),rfl⟩
  exact of_decide_eq_true (List.all_eq_true.mp hp _ hm)

theorem blocked (h : Principal 2 3 4 3 20 7 8 P Q f W J) (hr : Roots f)
    (hp : Bound (axis 0) P 8) : False :=
  no_cap (h.face (by decide) (by decide) (by decide) (by decide)) hr
    ⟨hp,h.poly.height⟩ ⟨h.right (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) hp,h.secondHeight⟩

theorem vanishes (h : Principal 2 3 4 3 20 7 8 P Q f W J) (hr : Roots f)
    (hb : CornerBound (dir 1 5) P 8 40) : W = 0 := by
  by_contra hn
  have hv := leadingCoeff_ne_zero.mpr hn
  rw [← coeff_natDegree] at hv
  by_cases hi : W.natDegree < 4
  · obtain ⟨B,S,hs,_,he⟩ := h.poly.jet (by decide) (N := 128) (by decide)
    exact hv (early (h.face (by decide) (by decide) (by decide) (by decide)) hr hi
      ⟨B,S,hs,he _ (by omega)⟩)
  obtain ⟨U,V,g,hu⟩ := h.lower hv (by omega) (l := 5) hb
  exact blocked g hr hu

theorem impossible (h : Branch P Q H z 100 2 3 76 20 4 1 4 3 7)
    (w : Normal P Q 2 3 80 20) : False := by
  obtain ⟨U,V,f,W,J,g,hb,ho,_,a,b,ha,hb',hU,hV⟩ := principal_with_scalars h w
    rfl (n := 8) rfl (Or.inl (by decide))
  have hr : Roots f := by
    refine ⟨g.root,fun t => ?_⟩
    rw [ho,← GD.unit_order h.col_ne]
    exact (masses h).2 _
  have hw := vanishes g hr hb
  subst W
  have hz : Below U V 40 1 := by
    apply Below.succ Below.start
    rw [pow_zero,one_mul]
    obtain ⟨A,R,hA,t,ht⟩ := g.poly.data
    exact ⟨A,R,fun e => hA (by rw [e,eval_zero]),t,by rw [ht,mul_zero]⟩
  have hk : Keller (MvPolynomial.C a*P) (MvPolynomial.C b*Q) := by
    obtain ⟨c,hc,he⟩ := h.minimal.keller
    exact ⟨a*(b*c),mul_ne_zero ha (mul_ne_zero hb' hc),by
      rw [jac_C_mul_left,jac_C_mul_right,he,map_mul,map_mul]⟩
  obtain ⟨A,hA⟩ := MomentOrder.column g.poly.height g.pos g.poly.origin hz
    (fun t _ => by have := order_le_degree (slice U (2*20)) t; have := g.top; omega)
    (C (z^4)) (u := 4) (E := 8) (F := 12)
    (by rw [hU]; exact h.leading_left.bound.undo_center a _)
    (by rw [hV]; exact h.leading_right.bound.undo_center b _) hk
  have hn : A.coeff 4 ≠ 0 := by
    intro he
    obtain ⟨B,S,hs,_,ht⟩ := g.poly.jet (by decide) (N := 128) (by decide)
    obtain ⟨D,L,hl,_,hm⟩ := hA.jet (by decide) (N := 128) (by decide)
    exact signal (g.face (by decide) (by decide) (by decide) (by decide)) hr
      g.poly.height g.secondHeight ⟨B,S,hs,ht 4 (by decide) |>.trans (coeff_zero 4)⟩
      ⟨D,L,hl,(hm 4 (by decide)).trans he⟩
  obtain ⟨U',V',g',hp,_⟩ := MomentOrder.lower_corner g hz hA hn (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by intro n q hn hn' hq he hd; interval_cases q <;> omega) (l := 5) hb
  exact blocked g' hr hp

end J2.ExtraSeven
