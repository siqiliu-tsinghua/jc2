module

public import J2.ThreeEightyFour.Sixteenths
import J2.Path.SingleOrbit

/-! # An eightfold point and four double points on the column of degree sixteen -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U : Plane K} {z J : K} {f : K[X]}

namespace Sixteenths

/-- Missing orders at the eightfold point are incompatible with the
total degree left over after imposing the four light conditions. -/
theorem lift_eight (h : Exterior 2 3 16 7 16 8 1 P Q f J)
    (hp : Level (dir 1 1) P 32) (hz : f.rootMultiplicity z = 8)
    (hl : ∀ t, t ≠ z → f.rootMultiplicity t ≤ 2)
    (hc : PowerContact 4 P z 16 13 7 U) :
    ∃ T : Plane K, x K^14 ∣ P-T^4 := by
  classical
  obtain ⟨g,hg,hd,he,hb⟩ := square h (.inl rfl)
  have ho (t : K) : f.rootMultiplicity t = 2*g.rootMultiplicity t := by
    rw [he,order_pow hg.ne_zero]
  suffices ∀ {q : ℕ} {F : K[X]}, q < 14 → PowerRow 4 P q F →
      q+F.natDegree ≤ 32 → g^3 ∣ F by
    obtain ⟨T,_,_,ht⟩ := Approx.lift (by decide : 1 < 4) hg.ne_zero hd hb hp this
    exact ⟨T,ht⟩
  intro q F hq hr hF
  have low (t : K) (ht : t ≠ z) : 3*g.rootMultiplicity t ≤ F.rootMultiplicity t := by
    have := hl t ht
    have := ho t
    by_cases hz' : f.rootMultiplicity t = 2
    · have := light h (.inl rfl) hz' (by omega) hr
      omega
    omega
  have high : 12 ≤ F.rootMultiplicity z := by
    by_contra! han
    have hc' := hc.order (m := 4) hr (by decide) (by decide) (by decide)
    let d := 12-F.rootMultiplicity z
    have hn := mul_ne_zero hr.nz (pow_ne_zero d (X_sub_C_ne_zero z))
    have hh : g^3 ∣ F*(X-C z)^d := by
      apply GD.dvd_of_orders (hg.pow 3).ne_zero
      intro t
      rw [order_pow hg.ne_zero,rootMultiplicity_mul hn,order_pow (X_sub_C_ne_zero z),
        rootMultiplicity_X_sub_C]
      by_cases ht : t = z
      · subst t
        rw [ite_eq_left rfl,mul_one]
        have := ho z
        unfold d
        omega
      exact (low t ht).trans (Nat.le_add_right _ _)
    have hh' := natDegree_le_of_dvd hh hn
    rw [natDegree_mul hr.nz (pow_ne_zero d (X_sub_C_ne_zero z)),natDegree_pow,
      natDegree_pow,natDegree_X_sub_C,hd] at hh'
    unfold d at hh'
    omega
  apply GD.dvd_of_orders (hg.pow 3).ne_zero
  intro t
  rw [order_pow hg.ne_zero]
  rcases eq_or_ne t z with rfl|ht
  · have := ho t
    omega
  exact low t ht

set_option maxHeartbeats 1200000 in
theorem eight (h : Exterior 2 3 16 7 16 8 1 P Q f J)
    (hp : Level (dir 1 1) P 32) (h₀ : f.rootMultiplicity 0 = 2)
    (hz : f.rootMultiplicity z = 8) (hl : ∀ t, t ≠ z → f.rootMultiplicity t ≤ 4) :
    False := by
  have hl' (t : K) (ht : t ≠ z) : f.rootMultiplicity t ≤ 2 := by
    have hv := h.index.dvd (by decide) t
    have := hl t ht
    by_contra! hlt
    have h₄ : f.rootMultiplicity t = 4 := by omega
    have hh := h.index.mem h.toFace (l := [2,4])
      (by simp only [List.mem_cons,List.not_mem_nil,or_false];rintro _ (rfl|rfl)
          · exact ⟨0,h₀⟩
          · exact ⟨t,h₄⟩) 2
    exact (by decide +kernel : 8 ∉ candidates 2 2 3 16 7 [2,4]) hh
  obtain ⟨U,V,H,a,b,d,e,L,path,c,t,_,sp,ho,hm⟩ := h.index.choices hz
    (h.toFace.chart hz (by decide)) (parent h.toFace h₀ z) (by decide +kernel)
  rw [show (live 2 3 16 7 2 0 1 8).filter (compatible 2 3 16 8) =
      [⟨13,7,8,36,1,[1]⟩] by decide +kernel,List.mem_singleton,Choice.mk.injEq] at hm
  obtain ⟨rfl,rfl,_,_,h₁,_⟩ := hm
  rw [h₁] at ho
  obtain ⟨T,ht⟩ := lift_eight h hp hz hl' (path.powerContact c.first t.first)
  obtain ⟨W,hw⟩ := path.power ht
  exact sp.no_lift (m := 4) t ho rfl c.first rfl (by decide) (by decide) (by decide)
    (by decide) (by decide) hw

end Sixteenths

theorem track29 (g : Routed P Q H z 2 3 112 16 112 16 8 1 16 7 8 ⟨112,16,[]⟩) : False := by
  have h := g.toBranch
  obtain ⟨hz,hl⟩ := h.single_orbit (l := 4) (by decide) (by decide +kernel)
  obtain ⟨U,V,J,hv,hp,_,h₀⟩ := Sixteenths.reduce (i := 8) h hz
    (by decide +kernel) (by decide +kernel)
  exact Sixteenths.eight hv hp h₀ hz hl

end J2.ThreeEightyFour
