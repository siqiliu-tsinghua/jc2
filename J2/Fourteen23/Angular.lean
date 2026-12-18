module

public import J2.Fourteen23.Quiet
public import J2.TwoRoots.Bracket

/-! # The terminal equation and the lattice gaps of its first two variations -/

@[expose] public section
noncomputable section
namespace J2.Fourteen23
open Polynomial Poles Residue CommonRow Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R U V H : Plane K}
    {f g A B D E T W : K[X]} {J z v a b : K} {i j k m n : ℕ}
    {F : ℕ → Plane K → Plane K → Plane K}

omit [CharZero K] [IsAlgClosed K] in
theorem row_entry (h : Bound (inward 2 3) P (-((2:ℤ)*m))) (i j : ℕ) :
    (coeffX (focus 2 3 m P) i).coeff j = entry (zoom 2 3 P) (i+2*m) j := by
  rw [coeffX_coeff,zoom_eq (m := 2*m) (by push_cast; exact h),entry_pad]
  simp [focus]

omit [CharZero K] [IsAlgClosed K] in
theorem gap (h : Bound (inward 2 3) P (-((2:ℤ)*m))) (he : ¬i+2*m ≡ 2*j [MOD 3]) :
    (coeffX (focus 2 3 m P) i).coeff j = 0 := by
  rw [row_entry h]
  exact entry_zoom_zero _ (by decide : 0 < 3) he

omit [CharZero K] [IsAlgClosed K] in
theorem row_le (h : Bound (inward 2 3) P (-((2:ℤ)*m))) (he : i+2*m < 2*(j+1)) :
    (coeffX (focus 2 3 m P) i).natDegree ≤ j := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro t ht
  rw [row_entry h,← slice_coeff,slice_zoom]
  exact X_pow_dvd_iff.mp (dvd_mul_right _ _) _ (by omega)

namespace Local
variable (h : Local P Q f J)
include h

theorem terminal : ∃ u L : K, EndForm 2 3 14 3 (border (angP P)) (border (angQ Q)) u L ∧ L ≠ 0 := by
  obtain ⟨F,hF,_⟩ := order_factor h.full.monic.ne_zero 0
  rw [h.root] at hF
  have ht := h.tied
  have hs : Shifts 2 3 4 14 (center 0 P) (center 0 Q) P Q := by
    simpa [center] using (Shifts.refl (r := 2) (s := 3) (c := 4) (k := 14) (P := P) (Q := Q))
  have form := ht.endForm (h.full.at_zero h.root (by decide)) hs h.full.first h.full.second
    (h.full.centered 0) hF (d := 2) rfl (by decide) rfl
  exact ⟨_,_,form,by norm_num [h.full.jn]⟩

theorem source : ∃ L : K, L ≠ 0 ∧
    localJac 4 6 (angP P) (angQ Q) = x K^0*vertical (C L) := by
  obtain ⟨L,hn,he⟩ := Cluster.source (h.full.at_zero h.root (by decide)) h.tied
    (d := 2) (e := 10) ⟨by decide,by decide,by decide,by decide,by decide,rfl,rfl,le_rfl⟩
  exact ⟨L,hn,by simpa [angP,angQ] using he⟩

theorem amplitudes (n : ℕ) (hn : n = 0 ∨ n = 3) :
    ∀ u, Amplitude (border (angP P)) (X^n*border (angQ Q)) u → u ≠ 0 := by
  obtain ⟨a,L,t,hL⟩ := h.terminal
  rintro _ ⟨D,hd,he,hh⟩ rfl
  rw [t.da] at he hd
  rw [zero_mul] at he
  have hl : D.degree < 28 := degree_le_natDegree.trans_lt (by exact_mod_cast hd)
  rcases hn with rfl|rfl
  · exact moment t hL (by decide : 5 ≤ 5) (by decide) rfl hl hh he
  exact moment t hL (by decide : 5 ≤ 6) (by decide) rfl hl hh he

end Local

namespace Centered
variable (h : Centered P Q R f J)
include h

theorem terminal : ∃ u L : K, EndForm 2 3 14 3 (border (angP P)) (border (angQ Q)) u L ∧ L ≠ 0 :=
  h.localData.terminal

theorem source : ∃ L : K, L ≠ 0 ∧
    localJac 4 6 (angP P) (angQ Q) = x K^0*vertical (C L) :=
  h.localData.source

theorem amplitudes (n : ℕ) (hn : n = 0 ∨ n = 3) :
    ∀ u, Amplitude (border (angP P)) (X^n*border (angQ Q)) u → u ≠ 0 :=
  h.localData.amplitudes n hn

end Centered

end J2.Fourteen23
