module

public import J2.Fourteen23.Zero
public import J2.Residue.ReadZoom
public import J2.Residue.NextAmplitude

/-! # Centring the common difference and the three physical residues -/

@[expose] public section
noncomputable section
namespace J2.Fourteen23
open Polynomial Poles Residue ThreeSixes TwoRows CommonRow Cluster Moment

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R U V H : Plane K}
    {f g A B D E T W : K[X]} {J z v a b : K} {i j k m n : ℕ}
    {F : ℕ → Plane K → Plane K → Plane K}

/-- A common corrected difference divisible by the source power. -/
def SourceRow (P Q : Plane K) : Prop :=
  ∃ F, Expansion 2 3 F ∧ x K^46 ∣ F 10 P Q

omit [CharZero K] [IsAlgClosed K] in
theorem SourceRow.change (h : SourceRow P Q) (Z : Plane K) :
    SourceRow (subst (x K) Z P) (subst (x K) Z Q) := by
  obtain ⟨F,hF,W,hW⟩ := h
  refine ⟨F,hF,subst (x K) Z W,?_⟩
  rw [hF.move,hW,map_mul,map_pow,subst_x]

structure Centered (P Q R : Plane K) (f : K[X]) (J : K) : Prop where
  full : Full P Q R f J
  root : f.rootMultiplicity 0 = 14
  other : ∀ t, t ≠ 0 → f.rootMultiplicity t ≤ 2
  double : ∃ t, f.rootMultiplicity t = 2
  src : SourceRow P Q

theorem centered (h : Branch P Q H z 110 2 3 90 20 5 1 10 4 14) :
    ∃ U V W : Plane K, ∃ f J, Centered U V W f J := by
  obtain ⟨U,V,W,f,J,g,r,h₀,hi⟩ := enter h
  obtain ⟨F,L,e,hw,_⟩ := hi.witness
  obtain ⟨G,hG,_⟩ := hw.eq
  have he : SourceRow U V := ⟨F,e,G,hG⟩
  have ht (b : K) : (f.comp (X+C (z^5))).rootMultiplicity b = f.rootMultiplicity (b+z^5) :=
    by
      rw [order_comp g.monic.ne_zero (by rw [derivative_add,derivative_C];simp),
        Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C]
  refine ⟨_,_,_,_,_,g.translate (z^5),by rw [ht,zero_add,r.root],?_,
    ⟨-z^5,by rw [ht,neg_add_cancel,h₀]⟩,he.change _⟩
  intro t hn
  rw [ht]
  exact r.other _ (by simpa)

namespace Centered
variable (h : Centered P Q R f J)
include h

omit [CharZero K] [IsAlgClosed K] in
theorem heavy : Heavy P Q f J 0 := ⟨h.full.toFace,h.root,h.other⟩

omit [CharZero K] [IsAlgClosed K] in
theorem move (a : K) : Centered (tilt a P) (tilt a Q) (tilt a R) f J :=
  ⟨h.full.shear (by decide) (by decide) a,h.root,h.other,h.double,h.src.change _⟩

theorem tied : Tie P Q 2 3 14 2 3 := by simpa [center] using h.heavy.tie

theorem value (ht : Mark P (y K^j*Q) 40 g) (hi : i ≤ 14) :
    Value P (y K^j*Q) 28 256 i (g.coeff i) := by
  obtain ⟨Z,hw,he⟩ := TwoRows.piece ht h.full.table.monic 256
  have hh : (border P).rootMultiplicity 0 = 28 := by
    rw [h.full.first,order_pow h.full.monic.ne_zero,h.root]
  have hv := hw.select_power hh (by decide) (by decide) (by omega : i+2*(2*10) < 256)
    (h.full.source.multiple _) (by
      intro t ht _
      rw [h.full.first,order_pow h.full.monic.ne_zero]
      have := h.other t ht
      interval_cases f.rootMultiplicity t <;> constructor <;> omega)
  rw [← he,slice_coeff]
  simpa only [center,map_zero,add_zero,subst_id,AlgHom.id_apply] using hv

omit [CharZero K] [IsAlgClosed K] in
theorem marks (j : ℕ) : ∃ g, Mark P (y K^j*Q) 40 g := by
  obtain ⟨Z,hZ⟩ := MomentOrder.moment_table h.full.table (by decide) (by decide) j
  exact ⟨_,TwoRows.mark hZ⟩

end Centered

end J2.Fourteen23
