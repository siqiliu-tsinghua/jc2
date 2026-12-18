module

public import J2.RationalMinors.Crossing
public import J2.RationalMinors.Shear
public import J2.Poles.SharpBox

/-! # Simultaneous rectangular bounds and principal minor bounds after a sharp pole -/

@[expose] public section
noncomputable section
namespace J2.RationalMinors
open Polynomial Residue Minors
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q H : Plane K} {z : K} {r s u b A q D c M k d N e : ℕ}

theorem boxed (h : Branch P Q H z (A+b) r s M b u 1 D c k)
    (hc : Centered P Q r s A b q) (hw : u*b = A) (hq : A < q+b)
    (he : r*D+e = s*D) (hN : 0 < N) (d : ℕ) (x : K)
    (pole : ∀ {R : Plane K} {L : K[X]}, Top (axis 1) P (↑(r*b:ℕ)) →
      Fraction P Q (r*b) L R → L*slice P (r*b) ≠ 0 →
      slice R (r*b-1) ≠ 0 ∧ (L*slice P (r*b)).rootMultiplicity 0 ≤
        (slice R (r*b-1)).rootMultiplicity 0 + u) :
    ∃ (U V : Plane K) (J : K) (B : Plane K) (L : ℕ → K[X]),
      Poles.Face r s D c b U V ((GD.unitLeading (col H)).comp (X+C x)) J ∧
      Minors.Table U V B (r*b) N d L ∧ border B = border U ∧
      Cap (r*b) (r*q) u e N d L ∧ Moment.Box U (r*D) (r*b) ∧ Moment.Box V (s*D) (s*b) := by
  obtain ⟨T,ht⟩ := hc.toNormal.horizontal_data
  have hp := ht.minimal.horizontal ht.left
  have hv := ht.minimal.horizontal_right ht.right
  have hm := Nat.mul_pos h.degrees.left_pos ht.pos
  obtain ⟨n,R,hr⟩ := fraction hp.bound hm hv.bound
  have ha := pow_ne_zero n ht.top_orders.1
  obtain ⟨hn,ho⟩ := pole hp hr (mul_ne_zero ha ht.top_orders.1)
  obtain ⟨p,hp',hu,hw'⟩ := ht.crossing_shift (ht.only_center hc hq.le) h.edge.up hw hr ha hn
    ho h.leading_left.bound h.leading_right.bound
  let W (U V : Plane K) := Moment.Box (translateY p U) (r*D) (r*b) ∧
    Moment.Box (translateY p V) (s*D) (s*b)
  have hW (a f : K) : W (MvPolynomial.C a*reindex (J2.mixed u 1) (↑(r*D:ℕ)) 1 P)
      (MvPolynomial.C f*reindex (J2.mixed u 1) (↑(s*D:ℕ)) 1 Q) := by
    refine ⟨⟨?_,((reindex_y _ hp.bound).C_mul _).translateY p⟩,
      ⟨?_,((reindex_y _ hv.bound).C_mul _).translateY p⟩⟩
    · rw [translateY,map_mul,subst_C]
      exact hu.C_mul a
    rw [translateY,map_mul,subst_C]
    exact hw'.C_mul f
  obtain ⟨U,V,J,B,L,g,t,hb,hcap,h₁,h₂⟩ := crossing_keep h hc hw hq he hN d hW
  have g' := g.move hp'
  have htop : (slice (translateY p U) (r*b)).eval 0 = 1 := by
    rw [slice_border,g'.first,← show ((GD.unitLeading (col H))^r).natDegree = r*b by
      rw [natDegree_pow,g.degree],coeff_natDegree]
    exact (g.monic.pow _).leadingCoeff
  obtain ⟨E,A',t',hb'⟩ := local_table h₁.right hm htop (translateY p V) hN d
  have hcap' : Cap (r*b) (r*q) u e N d A' :=
    hcap.shear t t' (by rw [hb',translateY_border hp',hb,translateY_border hp']) hm
  have rt := t'.centered hm x
  exact ⟨_,_,_,_,_,g'.translate x,rt,by rw [border_center,hb',border_center],
    hcap'.centered t' rt hm,h₁.centered x,h₂.centered x⟩

end J2.RationalMinors
