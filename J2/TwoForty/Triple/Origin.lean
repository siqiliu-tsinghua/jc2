module

public import J2.TwoForty.Triple.Physical
public import J2.TwoForty.Triple.Edge
public import J2.TwoForty.Triple.Relations

/-! # Reduction of the three-triple branch to six angular rows -/

@[expose] public section
noncomputable section
namespace J2.TwoForty.First
open MvPolynomial Residue

variable {K : Type*} [Field K] {P Q E F : Plane K} {J z α β a : K} {f : Polynomial K}

/-- Only the six rows at the origin are now needed. -/
structure Origin (E F L U V : Plane K) (u J c d e r s : K) : Prop where
  data : Physical E F u J
  rel : Relations E F L U V c d e
  sharp : Sharp E F L V e
  rn : r ≠ 0
  approx : x K^6 ∣ L-(C r*y K+C s*(x K^4*y K))

theorem Frame.system [CharZero K] [IsAlgClosed K] (h : Frame P Q a J f)
    (ha : TripleAt (center a P) (center a Q) J) :
    ∃ E F L U V u c d e r s, Origin E F L U V u (2*J) c d e r s := by
  obtain ⟨g,o,b,ho⟩ := h.point
  obtain ⟨j,z,α,β,hw⟩ := ha.point
  obtain ⟨G,R,S,c,d,e,t,t₀,t₁,hf⟩ := h.fractions ho hw
  have h₀ : Contact G R 0 := Point.contact (f := g) (z := o) (α := 0) (β := b) (by simpa [center,subst_id] using ho) hf
    (by simpa [center,subst_id] using t₀)
  have h₁ := hw.contact hf t₁
  have h₂ := h₁.opposite (t.odd.odd (by decide)) (h.mirror_first t hf)
  obtain ⟨H,k,hk⟩ := t.reduce h.nz hf.first h₀ h₁ h₂
  obtain ⟨r,hr,L,hL,hl⟩ := t₀.lead
  obtain ⟨U,V,hU,_,hs⟩ := ho.parts hf hL hr hl
  have hl' : border L ≠ 0 := by
    rw [hl];exact mul_ne_zero (Polynomial.C_ne_zero.mpr hr) Polynomial.X_ne_zero
  obtain ⟨T,hT⟩ := divide_view hk hU hL hl'
  have hb : Bound (slope 7) L 7 := by
    have hb := view_bound G o 0 b
    rw [hL] at hb
    exact hb.unpad_dir
  have he := view_bound P o 0 b
  rw [ho.expand_left] at he
  obtain ⟨W,hV,hW⟩ := hs.adjust hb he.unpad_dir hT
  obtain ⟨p,s,hp⟩ := clean (view_support t.odd hL (t := -1) (by decide)) hb hr hl
  obtain ⟨u,hu⟩ := h.physical ho
  refine ⟨_,_,_,_,_,_,_,_,_,_,_,(hu.adjust k).shift p,hW.shift p,?_,hr,hp⟩
  simp only [Sharp,shear_border,map_sub,map_mul,border_x,mul_zero,zero_mul,sub_zero,hV]
  exact h.sharp t hf ho t₀.low hL hl hr hs

end J2.TwoForty.First
