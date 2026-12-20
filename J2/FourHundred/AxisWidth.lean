module

public import J2.Poles.Outer
public import J2.Poles.Forced
public import J2.Poles.Face
import J2.Cover.Full
import J2.Path.Column
import J2.GD.Positive.Normalize

/-! # Reducing the exterior width while retaining the finite axis at zero -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.Axis
open Polynomial Residue Poles

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {z J v : K}
    {f p q : K[X]} {m n i j N a b : ℕ}

abbrev pair (z : K) : K[X] := X^3*(X-C z)^7

def AxisAtZero (P Q : Plane K) : Prop :=
  ∃ p : K[X], p.eval 0 = 0 ∧ Bound (inward 10 1) (translateY p P) (-90) ∧
    Bound (inward 10 1) (translateY p Q) (-150)

structure Side (P Q : Plane K) (z J : K) : Prop extends
    Face 3 5 30 9 10 P Q (pair z) J where
  nz : z ≠ 0
  mark : (pair z).rootMultiplicity 0 = 3
  far : (pair z).rootMultiplicity z = 7
  upperP : Level (dir 1 3) P 30
  upperQ : Level (dir 1 3) Q 50
  axis : AxisAtZero P Q

private theorem back (p : K[X]) (t : K) (i : ℕ) (P : Plane K) :
    translateY (p-C t*X^i) (subst (x K) (shiftY i t) P) = translateY p P := by
  simp [translateY,shiftY,subst_subst,add_assoc]

theorem AxisAtZero.shift (h : AxisAtZero P Q) (t : K) (hi : 3 < i) :
    AxisAtZero (subst (x K) (shiftY i t) P) (subst (x K) (shiftY i t) Q) := by
  obtain ⟨p,hp,h₁,h₂⟩ := h
  exact ⟨p-C t*X^i,by simp [hp,show i ≠ 0 by omega],by rwa [back],by rwa [back]⟩

private theorem finite (h : Bound (mixed 10 1) P a) (t : K) :
    Bound (inward 10 1) (MvPolynomial.C t * reindex (mixed 10 1) a 1 P) (-(a:ℤ)) := by
  apply Bound.C_mul
  intro l hl
  obtain ⟨d,hd,rfl⟩ := reindex_hit hl
  rw [wt_inward,idx_left,idx_right,Int.toNat_of_nonneg (sub_nonneg.mpr (h d hd)),wt_mixed]
  omega

variable [CharZero K] [IsAlgClosed K]

theorem reduce (h : Face 3 5 30 9 10 P Q (pair z) J) (hn : z ≠ 0)
    (hz : (pair z).rootMultiplicity 0 = 3) (hw : (pair z).rootMultiplicity z = 7)
    (hp : Level (dir 1 11) P 30) (hq : Level (dir 1 11) Q 50) (ha : AxisAtZero P Q) :
    ∃ U V, Side U V z J := by
  have hf := h.monic.ne_zero
  have h₁ := pow_ne_zero 3 hf
  have hd : ((pair z)^3).natDegree = 30 := by rw [natDegree_pow,h.degree]
  have hm : ((pair z)^3).rootMultiplicity 0 = 9 := by rw [order_pow hf,hz]
  have hu : Upper 30 50 3 9 P Q ((pair z)^3) ((pair z)^5) J := by
    refine ⟨h.first,h.second,h₁,pow_ne_zero _ hf,by decide,by decide,hd,
      not_full_of_order h₁ (by rw [hm]; decide) (by rw [hm,hd]; decide),
      by decide,by decide,?_,h.jn,h.equation⟩
    intro u ha hb
    norm_num at ha hb
    omega
  obtain ⟨U,V,hs,g,_,_,hU,hV⟩ := hu.lower_preserving AxisAtZero
    (fun t hi g => g.shift t hi) ha (by decide : 3 ≤ 11) hp (w := axis 1)
    (by simp [axis]) (hp.axis_of_level (by decide)) (hq.axis_of_level (by decide))
  exact ⟨U,V,⟨⟨h.left,h.right,h.coprime,h.dp,h.bound,h.monic,h.degree,h.clock,
    g.first,g.second,g.jn,g.equation⟩,hn,hz,hw,hU,hV,hs⟩⟩

theorem input (h : Branch P Q H z 80 3 5 70 10 10 1 30 9 7) :
    ∃ (U V : Plane K) (w J : K), Side U V w J := by
  obtain ⟨a,b,J,_,_,g⟩ := Cover.face_coordinates h
  have hw := pow_ne_zero 10 h.root_ne
  have ho : (GD.unitLeading (col H)).rootMultiplicity 0 = 3 := by
    rw [GD.unit_order h.col_ne]
    have := h.col_zero
    omega
  have hs : (GD.unitLeading (col H)).rootMultiplicity (z^10) = 7 := by
    rw [GD.unit_order h.col_ne,h.col_order]
  have he := two_roots g.monic hw g.degree ho hs
  rw [he] at ho hs g
  have hu := h.leading_left.bound
  have hv := h.leading_right.bound
  rw [Nat.cast_one] at hu hv g
  have h₁ := hu.column_at h.degrees.left (n := 30) (γ := 11) rfl rfl
  have h₂ := hv.column_at h.degrees.right (n := 50) (γ := 11) rfl rfl
  obtain ⟨U,V,t⟩ := reduce g hw ho hs (h₁.C_mul a) (h₂.C_mul b)
    ⟨0,by simp,by simpa [translateY] using finite hu a,by simpa [translateY] using finite hv b⟩
  exact ⟨_,_,_,_,t⟩

theorem Side.terminal (h : Side P Q z J) :
    ∃ U V, Shifts 3 5 9 7 (center z P) (center z Q) U V ∧
      Chart U V 3 5 30 9 7 ∧ Tie U V 3 5 7 21 5 := by
  apply (h.chart h.far (by decide)).forced (b := 5) (a := 21) _ (by decide) (by decide)
  decide +kernel

end J2.FourHundred.Axis
