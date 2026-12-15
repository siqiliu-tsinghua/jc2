module

public import J2.DoubleSeven.Above

/-! # Transport of both moments at rational slopes -/

@[expose] public section
noncomputable section
namespace J2.DoubleSeven
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R S T Z U V : Plane K} {f g p q M : K[X]} {J u z a b c v w : K}
    {i j d n m B k l : ℕ}
variable {c₀ : ℤ} {E F : ℕ}

/-- Common records for the two residues, at a fixed precision exceeding
the cost of the subsequent local estimates. -/
structure Projection (P Q : Plane K) (E F : ℕ) (c : ℤ) (i : ℕ) : Prop where
  source : Source P Q E F c
  zero : ∃ R, Piece P Q P R 40 1024 ∧ ∀ j, entry R j 39 = 0
  linear : ∃ T, Piece P (y K*Q) P T 40 1024 ∧ entry T i 39 ≠ 0

theorem Twin.project (h : Twin P Q R f J) (hk : 0 < k)
    (hp : Level (dir k l) P 40) (hu : d+l = k*5) (hd : d*40 ≤ k*192)
    (hi : i+d = k*106+d*39) :
    ∃ U V, border U = faceCol (dir k l) (40*(l:ℤ)) P ∧
      U = reindex (dir k l) (40*l) 1 P ∧
      Projection U V (k*192-d*40) (k*288) ((k:ℤ)*2-d) i := by
  obtain ⟨hb,he⟩ := Residue.tilt h.table.first hp hu
  have s := h.reversed.change (by decide) hd hb
  rw [he] at s
  have ht : Bound (dir k l) P (40*(l:ℤ)) := hp
  refine ⟨_,_,ht.border_reindex _,rfl,s,⟨_,h.table.tilt hp hu _,?_⟩,?_⟩
  · intro j
    have hv : slice (invert 5 60 R) 39 = 0 := by
      ext n
      rw [slice_coeff,h.reverse_zero,coeff_zero]
    rw [← slice_coeff,slice_zoom,hv,map_zero,mul_zero,coeff_zero]
  obtain ⟨T,t,hl,_⟩ := h.first_moment
  have ht' := t.tilt hp hu (d+1024)
  have hi' : invert 5 61 (y K*Q) = y K*invert 5 60 Q := by
    simpa using h.table.invert_moment 1
  rw [hi',map_mul,show zoom d k (y K) = x K^d*y K from subst_y _ _,mul_assoc] at ht'
  obtain ⟨W,hw,he'⟩ := ht'.unpad
  refine ⟨W,hw,?_⟩
  rw [← entry_pad W i 39 d,← he',hi,entry_zoom d hk,t.reverse_entry (i := 4) rfl]
  exact hl

namespace Projection

theorem isolate (h : Projection P Q E F c₀ i) (hi : i+2*E < 1024)
    (hc : c₀ ≤ 0) (hs : ∀ z : K, z ≠ 0 → ((E:ℤ)+i-F)*(border P).rootMultiplicity z < E) :
    ∃ k B V, 0 < k ∧ (border P).rootMultiplicity 0 = k ∧
      Piece P (y K*Q) B V k 1024 ∧ border B = X^k ∧ entry V i (k-1) ≠ 0 := by
  obtain ⟨T,t,ht⟩ := h.linear
  obtain ⟨z,k,B,V,hk,_,hz,_,hv,he,hn⟩ := t.local_pole (by decide) (by omega : i < 1024) ht
  have hu : c₀*k ≤ E := (mul_nonpos_of_nonpos_of_nonneg hc (Int.natCast_nonneg _)).trans
    (Int.natCast_nonneg _)
  have ht' : z = 0 := by
    by_contra hl
    have hh := hs z hl
    rw [hz] at hh
    exact hh.not_ge (hv.power_weight hk he hi hn ((h.source.multiple _).centered z) hu)
  subst z
  refine ⟨_,B,V,hk,hz,?_,he,hn⟩
  simpa only [center,map_zero,add_zero,subst_id,AlgHom.id_apply] using hv

theorem restrict (h : Projection P Q E F c₀ i) (hi : i+2*E < 1024)
    (hc : c₀ ≤ 0) (hs : ∀ z : K, z ≠ 0 → ((E:ℤ)+i-F)*(border P).rootMultiplicity z < E)
    (hl : (border P).rootMultiplicity 0 < 40) :
    2*(E:ℤ) ≤ ((E:ℤ)+i-F)*(border P).rootMultiplicity 0 := by
  obtain ⟨k,B,V,hk,hz,hv,he,hn⟩ := h.isolate hi hc hs
  rw [hz] at hl ⊢
  obtain ⟨R,t,ht⟩ := h.zero
  have h₀ (j : ℕ) (hj : j ≤ i) : Value P Q k 1024 j 0 := by
    rw [← ht j]
    apply t.select_zero hz hk hl (by omega) h.source
    intro z ht' _
    exact ⟨(mul_nonpos_of_nonpos_of_nonneg hc (Int.natCast_nonneg _)).trans
      (Int.natCast_nonneg _),
      (mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)).trans_lt (hs z ht')⟩
  obtain ⟨D,U,hu,hd,_⟩ := h₀ i le_rfl
  have h₁ := Moment.replace_factor hu hv (hd.trans he.symm)
  have hr : Moment.Order P Q E F c₀ := by
    obtain ⟨u,hu⟩ := h.source
    rw [Moment.Order,hu]
    exact dvd_mul_left _ _
  have hm : Moment.Ratio P Q E F c₀ := by simpa using (hr.power 1).as_ratio
  by_contra! hh
  refine hn (Moment.second_order h₁ hv hk hm
    ((mul_nonpos_of_nonpos_of_nonneg hc (Int.natCast_nonneg _)).trans (Int.natCast_nonneg _))
    hi hh ?_)
  intro j hj
  exact Value.unique ⟨B,U,h₁,he,rfl⟩ (h₀ j hj) (by omega)

end Projection

end J2.DoubleSeven
