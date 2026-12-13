module

public import J2.TwoTen.Ten.Support

/-! # The finite chart t = δ x + x² Z, y = 1/x

Reverse the horizontal axis first. In the intermediate variables x and t/x
one removes x^E after translation by δ. The two horizontal bounds ensure
that this removal is exact even when the two centers are distinct.
-/

@[expose] public section
noncomputable section
namespace J2.TwoTen.Ten
open MvPolynomial Residue

variable {K : Type*} [Field K] {P Q : Plane K} {E r : ℕ} {δ : K}

def back (E : ℕ) (P : Plane K) := reindex (axis 0) E 1 P
def middle (E : ℕ) (P : Plane K) := reindex (mixed 1 1) E 0 (back E P)
def chart (E : ℕ) (δ : K) (P : Plane K) :=
  reindex (inward 1 1) (-↑E) 1 (center δ (middle E P))

namespace Box
variable (h : Box P E r δ)
include h

theorem mixed_bound : Bound (mixed 1 1) (back E P) E := by
  intro m hm
  obtain ⟨d,hd,rfl⟩ := reindex_hit hm
  have hp := h.side d hd
  have ht := h.degree d hd
  rw [wt_dir] at ht
  rw [wt_axis] at hp
  rw [wt_mixed,idx_left,idx_right,wt_axis]
  omega

theorem middle_hit {m : Exponent} (hm : m ∈ (middle E P).support) :
    ∃ d ∈ P.support, (m 0:ℤ) = 2*E-d 0-d 1 ∧ (m 1:ℤ) = E-(d 0:ℤ) := by
  obtain ⟨s,hs,rfl⟩ := reindex_hit hm
  have hv := h.mixed_bound s hs
  obtain ⟨d,hd,rfl⟩ := reindex_hit hs
  have hp := h.side d hd
  rw [wt_axis] at hp
  rw [wt_mixed,idx_left,idx_right,wt_axis] at hv
  refine ⟨d,hd,?_⟩
  rw [wt_mixed,idx_left,idx_right,idx_right,idx_left,wt_axis]
  omega

theorem high : Bound ordinary (middle E P) (E+(r:ℤ)) := by
  intro m hm
  obtain ⟨d,hd,h₁,h₂⟩ := h.middle_hit hm
  have hp := h.inner d hd
  rw [wt_inward] at hp
  rw [wt_ordinary,degree_pair]
  omega

theorem height : Bound (axis 1) (middle E P) E := by
  intro m hm
  obtain ⟨d,_,_,h₂⟩ := h.middle_hit hm
  rw [wt_axis]
  omega

theorem identity :
    y K^E*middle E P = subst (x K*y K) (y K) (invert 1 (2*E) P) := by
  rw [P.as_sum,middle,back,invert,map_sum,map_sum,Finset.mul_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have ha := h.side d hd
  have hb := h.degree d hd
  rw [wt_axis] at ha
  rw [wt_dir] at hb
  rw [reindex_monomial,reindex_term,wt_mixed,idx_left,idx_right,wt_axis,
    reindex_term,wt_dir,map_mul,map_mul,map_pow,map_pow,subst_C,subst_x,subst_y,mul_pow]
  have he : (↑E-(1*(d 1:ℤ)-1*↑((↑E-(d 0:ℤ)).toNat))).toNat =
      (↑(2*E:ℕ)*↑(1:ℕ)-((d 0:ℤ)*1+d 1*↑(1:ℕ))).toNat := by omega
  rw [he]
  have he' : E+((↑E-(d 0:ℤ)).toNat) =
      (↑(2*E:ℕ)*↑(1:ℕ)-((d 0:ℤ)*1+d 1*↑(1:ℕ))).toNat+d 1 := by omega
  rw [mul_left_comm, mul_left_comm (y K^E),← pow_add,he',pow_add]
  ring

theorem low : Bound (inward 1 1) (center δ (middle E P)) (-↑E) := by
  by_cases hn : δ = 0
  · have hc : center (0:K) = AlgHom.id K (Plane K) := by ext i; fin_cases i <;> simp [center]
    rw [hn,hc,AlgHom.id_apply]
    intro m hm
    obtain ⟨d,hd,h₁,h₂⟩ := h.middle_hit hm
    have hp := h.half hn d hd
    rw [wt_dir] at hp
    rw [wt_inward]
    omega
  let Y := y K+C δ
  have hy : Top (inward 1 1) Y 0 := by
    refine ⟨((bound_y K _).mono (by decide)).add (bound_C _ _),?_⟩
    rw [show Y = y K+C δ from rfl,map_add,(bound_y K (inward 1 1)).face_zero (by decide),
      zero_add]
    exact (top_C _ hn).ne
  have hb : Bound (inward 1 1) (center δ (invert 1 (2*E) P)) (-↑E) := by
    rw [invert,← reindex_shear (l := 1) (by decide)]
    intro m hm
    obtain ⟨d,hd,rfl⟩ := reindex_hit hm
    have hs := h.other d hd
    rw [wt_axis] at hs
    rw [wt_inward,idx_left,idx_right,wt_dir]
    omega
  have hf := hb.subst ((bound_x K (inward 1 1)).mul hy.bound) (bound_y K _)
  have he : Y^E*center δ (middle E P) =
      subst (x K*Y) (y K) (center δ (invert 1 (2*E) P)) := by
    have hh := congrArg (center δ) h.identity
    simpa only [center,Y,map_mul,map_pow,map_add,subst_subst,subst_x,subst_y,subst_C] using hh
  rw [← he] at hf
  by_cases hp : center δ (middle E P) = 0
  · rw [hp]; exact bound_zero _ _
  obtain ⟨u,ht⟩ := top_exists (inward 1 1) hp
  have := ((hy.pow E).mul ht).le hf
  exact ht.bound.mono (by omega)

theorem small : Bound (axis 0) (chart E δ P) r := by
  have hb : Bound ordinary (center δ (middle E P)) (E+(r:ℤ)) :=
    h.high.subst (bound_x _ _) ((bound_y _ _).add ((bound_C _ _).mono (by decide)))
  intro m hm
  obtain ⟨d,hd,rfl⟩ := reindex_hit hm
  have ht := hb d hd
  rw [wt_ordinary,degree_pair] at ht
  rw [wt_axis,idx_left,wt_inward]
  omega

theorem large : Bound (axis 1) (chart E δ P) E :=
  reindex_y _ (h.height.subst (bound_x _ _) ((bound_y _ _).add ((bound_C _ _).mono (by decide))))

end Box

end J2.TwoTen.Ten
