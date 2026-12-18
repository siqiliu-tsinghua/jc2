module

public import J2.RationalMinors.Crossing
public import J2.ThreeFortyFour.Third
public import J2.ThreeFortyFour.Fourteen
public import J2.Path.SingleOrbit

/-! # The third principal minor with a remaining horizontal mass of six -/

@[expose] public section
noncomputable section
namespace J2.ThreeSixty
open Polynomial Residue Poles
open scoped Classical

open ThreeFortyFour
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R : Plane K} {z J : K} {f : K[X]}

theorem twentySix (g : Routed P Q H z 2 3 90 30 84 30 3 1 6 2 26 ⟨84,3,[]⟩) : False := by
  obtain ⟨hz,hl⟩ := g.toBranch.single_orbit (l := 3) (by decide) (by decide +kernel)
  obtain ⟨U,V,J,B,L,h,t,hb,cap⟩ := RationalMinors.crossing g.toBranch g.centered rfl
    (by decide) (e := 6) rfl (N := 100) (by decide) 2 (z^3)
  let F := GD.unitLeading (col H)
  have ho (x : K) : (F.comp (X+C (z^3))).rootMultiplicity x = F.rootMultiplicity (x+z^3) := by
    rw [order_comp (GD.unit_monic g.col_ne).ne_zero (by rw [derivative_add,derivative_C]; simp),eval_add,eval_X,eval_C]
  have hr : (F.comp (X+C (z^3))).rootMultiplicity 0 = 26 := by rw [ho,zero_add,hz]
  have hs (x : K) (hx : x ≠ 0) : (F.comp (X+C (z^3))).rootMultiplicity x ≤ 2 := by
    obtain ⟨S,hS⟩ := h.clock
    have hv := hS.no_resonance x
    have hl' := hl (x+z^3) (by simpa using hx)
    change _ * (F.comp (X+C (z^3))).rootMultiplicity x ≠ _ at hv
    rw [ho] at hv ⊢
    unfold F at hv ⊢
    omega
  have hc := h.at_zero hr (by decide)
  have hw (i j : ℕ) (hj : j ≤ 4) (hi : 3*i ≤ 18+j) :
      (L j).coeff i = 0 ↔ 3*i < 18+j := by
    obtain ⟨R,hw,he⟩ := t j hj
    rw [← he,slice_coeff]
    apply Fourteen.leading hc _ hj hi
    have hu : (border B).rootMultiplicity 0 = 52 := by
      rw [hb,h.first,order_pow h.monic.ne_zero,hr]
    have hh := hw.select_power hu (by decide) (by decide) (i := i)
      (by omega : i+2*(2*6) < 100) (h.source.multiple _) (by
        intro x hx _
        rw [hb,h.first,order_pow h.monic.ne_zero]
        have hs' := hs x hx
        unfold F at hs'
        have hle : (↑(2*6:ℕ)+i-↑(3*6:ℕ):ℤ) ≤ 2 := by omega
        exact ⟨by omega,lt_of_le_of_lt (mul_le_mul_of_nonneg_right hle (Int.natCast_nonneg _))
          (by omega)⟩)
    simpa only [center,map_zero,add_zero,subst_id,AlgHom.id_apply] using hh
  obtain ⟨hd,hn⟩ := third_initial (M := L) (fun i j hj hi => (hw i j hj hi.le).mpr hi)
    (mt (hw 6 0 (by decide) le_rfl).mp (by decide))
    (mt (hw 7 3 (by decide) le_rfl).mp (by decide))
  exact hn (cap (h := 3) (i := 20) (n := 25) (by decide) (by decide)
    (by decide) (by decide) (by decide) hd)

end J2.ThreeSixty
