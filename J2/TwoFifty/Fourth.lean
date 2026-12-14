module

public import J2.TwoFifty.Late
public import J2.TwoFifty.Equality

/-! # The late paired triples force and forbid a fourth-power approximation -/

@[expose] public section
noncomputable section
namespace J2.TwoFifty
open Polynomial Poles Residue

open Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H U V S : Plane K} {J z w t : K} {f g : Polynomial K}

abbrev inner (U : Plane K) := focus 3 2 (4*6) U

omit [CharZero K] in
theorem Late.power (l : Late U V H z) :
    ∃ g : Polynomial K, g.natDegree = 6 ∧ border (inner U) = g^4 := by
  obtain ⟨_,hd,⟨a,ha,hf⟩,_⟩ := l.split.normalized l.tie
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq a (by decide : 0 < 4)
  have hn : u ≠ 0 := by rintro rfl; simp [← hu] at ha
  exact ⟨C u*GD.unitLeading (col H),by rw [natDegree_C_mul hn,hd],
    by rw [inner,hf,mul_pow,← map_pow,hu]⟩

theorem Late.size {q : ℕ} (l : Late U V H z) (h : PowerRow 4 (inner U) q g) :
    (q = 1 → 18 ≤ g.natDegree) ∧ (q = 2 → 16 ≤ g.natDegree) := by
  have order (y : K) (hy : (col H).rootMultiplicity y = 3) :
      9 ≤ g.rootMultiplicity y ∨ 12 ≤ 2*q+g.rootMultiplicity y := by
    have h' := l.chart.child l.tie l.cut l.split y hy (by decide)
    have ht : PowerContact 4 (inner U) y (4*3) 1 2 (center y (inner U)) :=
      ⟨h'.first,(late_tie h').first,fun hr => hr.at_center _⟩
    simpa using ht.order h (by decide) (by decide) (by decide)
  have := order z l.pos
  have := order (-z) l.neg
  have := Cover.two_orders h.nz (neg_ne_self.mpr l.nz).symm
  omega

theorem Late.approx (l : Late U V H z) (p : TwoHundred.Positions f w t)
    (h : Four P Q R f J) (hl : Level (dir 1 1) P 40)
    (path : Shifts 4 5 4 6 (center w P) (center w Q) U V) :
    ∃ T, x K^3 ∣ inner U-T^4 := by
  obtain ⟨A,hA⟩ := light h p.origin 4
  obtain ⟨B,hB⟩ := light h p.light 4
  obtain ⟨g,hg,h₆⟩ := l.power
  have hU : PowerContact 4 P w (4*6) 3 2 U :=
    path.powerContact l.chart.first l.tie.first
  have lift : ∃ S, border S = f ∧ Level (dir 1 1) S 10 ∧ x K^14 ∣ P-S^4 := by
    apply Approx.lift (by decide) h.monic.ne_zero h.degree h.first hl
    intro i L hi hR hd
    have h₃ := hA.order hR (by decide) (by decide) (by decide)
    have h₄ := hB.order hR (by decide) (by decide) (by decide)
    have h₅ := hU.order hR (by decide) (by decide) (by decide)
    have ha : 6 ≤ L.rootMultiplicity 0 := by omega
    have hb : 6 ≤ L.rootMultiplicity t := by omega
    have hc : 18 ≤ L.rootMultiplicity w := by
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

theorem fourth (b : Branch P Q H w 50 4 5 40 10 5 1 10 4 6) : False := by
  obtain ⟨P,Q,R,f,J,w,t,h,p⟩ := profile (Or.inr rfl) b
  obtain ⟨U,V,H,z,path,l⟩ := late h p
  obtain ⟨P,Q,R,h,hl⟩ := sharpen h p.heavy (by decide) (by decide) (by
    intro y hy
    by_cases he : y = 0
    · rw [he,p.origin]
    have := three_orders h.monic.ne_zero hy he p.left
    rw [h.degree,p.origin,p.heavy] at this
    omega) (fun hv => l.nonzero (hv.power_path (by decide) path))
  obtain ⟨U,V,H,z,path,l⟩ := late h p
  obtain ⟨T,hT⟩ := l.approx p h hl path
  obtain ⟨a,b,J,_,_,hf⟩ := normalized_child l.chart l.tie l.cut l.split
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq a (by decide : 0 < 4)
  apply late_root hf ((GD.unit_order (l.split.col_ne l.tie.bp) z).trans l.pos)
    (S := MvPolynomial.C c*T)
  rw [mul_pow,← map_pow,hc,← mul_sub]
  exact dvd_mul_of_dvd_right hT _

end J2.TwoFifty
