module

public import J2.Six350.Square
public import J2.Six350.Equality

/-! # The paired triples force and forbid a square approximation -/

@[expose] public section
noncomputable section
namespace J2.Six350
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V : Plane K} {f g : K[X]} {z J w t : K}

abbrev inner (U : Plane K) := Cluster.focus 3 2 (2*6) U

omit [CharZero K] in
theorem Triple.power (l : Triple 2 3 2 5 U V H z) :
    ∃ g : Polynomial K, g.natDegree = 6 ∧ border (inner U) = g^2 := by
  obtain ⟨_,hd,⟨a,ha,hf⟩,_⟩ := l.split.normalized l.tie
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq a (by decide : 0 < 2)
  have hn : u ≠ 0 := by rintro rfl; simp [← hu] at ha
  exact ⟨C u*GD.unitLeading (col H),by rw [natDegree_C_mul hn,hd],
    by rw [inner,hf,mul_pow,← map_pow,hu]⟩

theorem Triple.size {q : ℕ} (l : Triple 2 3 2 5 U V H z) (h : PowerRow 2 (inner U) q g) :
    (q = 1 → 6 ≤ g.natDegree) ∧ (q = 2 → 4 ≤ g.natDegree) := by
  have order (y : K) (hy : (col H).rootMultiplicity y = 3) :
      3 ≤ g.rootMultiplicity y ∨ 6 ≤ 2*q+g.rootMultiplicity y := by
    have h' := l.chart.child l.tie l.cut l.split y hy (by decide)
    have ht : PowerContact 2 (inner U) y (2*3) 1 2 (center y (inner U)) :=
      ⟨h'.first,(terminal_tie h').first,fun hr => hr.at_center _⟩
    simpa using ht.order h (by decide) (by decide) (by decide)
  have := order z l.pos
  have := order (-z) l.neg
  have := Cover.two_orders h.nz (neg_ne_self.mpr l.nz).symm
  omega

theorem Triple.approx (l : Triple 2 3 2 5 U V H z) (p : TwoHundred.Positions f w t)
    (h : Two P Q R f J) (hl : Level (dir 1 1) P 20)
    (path : Shifts 2 7 4 6 (center w P) (center w Q) U V) :
    ∃ T, x K^3 ∣ inner U-T^2 := by
  obtain ⟨A,hA⟩ := light h p.origin
  obtain ⟨B,hB⟩ := light h p.light
  obtain ⟨g,hg,h₆⟩ := l.power
  have hU : PowerContact 2 P w (2*6) 3 2 U :=
    path.powerContact l.chart.first l.tie.first
  have lift : ∃ S, border S = f ∧ Level (dir 1 1) S 10 ∧ x K^14 ∣ P-S^2 := by
    apply Approx.lift (by decide) h.monic.ne_zero h.degree h.first hl
    intro i L hi hR hd
    have h₃ := hA.order hR (by decide) (by decide) (by decide)
    have h₄ := hB.order hR (by decide) (by decide) (by decide)
    have h₅ := hU.order hR (by decide) (by decide) (by decide)
    have ha : 2 ≤ L.rootMultiplicity 0 := by omega
    have hb : 2 ≤ L.rootMultiplicity t := by omega
    have hc : 6 ≤ L.rootMultiplicity w := by
      by_contra! hc
      have hs := three_orders hR.nz p.right.symm p.left.symm p.sep
      obtain ⟨u,M,hM,hm,hm'⟩ := hU.descend hR (by decide) (by decide) (by decide)
        (by omega) hg h₆
      have := l.size hM
      have := hM.pos
      omega
    rw [three_exact h.monic h.degree p.right p.left p.sep p.origin p.light p.heavy,
      mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul]
    exact three_dvd hR.nz p.right p.left p.sep ha hb hc
  obtain ⟨S,_,_,hS⟩ := lift
  obtain ⟨T,hT⟩ := path.power hS
  apply Approx.focus_lift (a := 3) (b := 2) (by decide) (by decide) l.chart.first l.tie.first
    (by decide) (by decide) hg h₆ hT
  intro i L hL hd
  have := l.size hL
  have := hL.pos
  omega

theorem two (b : Branch P Q H w 50 2 7 40 10 5 1 10 4 6) : False := by
  obtain ⟨P,Q,R,f,J,w,t,h,p⟩ := profile (by decide) b
  obtain ⟨U,V,H,z,path,l⟩ := triple (a := 3) (d := 2) (e := 5)
    (by decide) (by decide +kernel) h p
  obtain ⟨P,Q,R,h,hl⟩ := sharpen h p (fun hv => l.nonzero (j := 5)
    (hv.power_path (by decide) path) (by decide) (by decide) (by decide) rfl (by decide)
    two_residue)
  obtain ⟨U,V,H,z,path,l⟩ := triple (a := 3) (d := 2) (e := 5)
    (by decide) (by decide +kernel) h p
  obtain ⟨T,hT⟩ := l.approx p h hl path
  obtain ⟨a,b,J,_,_,hf⟩ := normalized_child l.chart l.tie l.cut l.split
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq a (by decide : 0 < 2)
  apply no_square hf ((GD.unit_order (l.split.col_ne l.tie.bp) z).trans l.pos)
    (S := MvPolynomial.C c*T)
  rw [mul_pow,← map_pow,hc,← mul_sub]
  exact dvd_mul_of_dvd_right hT _

end J2.Six350
