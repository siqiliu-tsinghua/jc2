module

public import J2.Eight378.Passage
public import J2.Path.Apply

/-! # The double ramified side at horizontal height eighteen -/

@[expose] public section
noncomputable section
namespace J2.Eight378
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H T : Plane K} {z : K}

theorem track5 (g : Routed P Q H z 2 3 108 18 24 9 3 1 3 2 8
    ⟨108,18,[(⟨42,12,6,1,6⟩,[3]),(⟨108,18,11,1,18⟩,[6])]⟩) : False := by
  obtain ⟨_,_,hp⟩ := g.legs
  cases hp with
  | cons side tail =>
  obtain ⟨L,l,s⟩ := side.realize
  obtain ⟨G,n,t⟩ := tail.head.realize
  have hs : 12 = 9+1*l := s.rise
  have ht : 18 = 12+1*n := t.rise
  obtain rfl : l = 3 := by omega
  obtain rfl : n = 6 := by omega
  obtain ⟨T,hT⟩ := g.centered.toNormal.horizontal_data
  have hP : Top (axis 1) P (↑(2*18:ℕ)) := hT.minimal.horizontal hT.left
  have hQ : Top (axis 1) Q (↑(3*18:ℕ)) := hT.minimal.horizontal_right hT.right
  obtain ⟨n,R,hr⟩ := fraction hP.bound (by decide) hQ.bound
  have hne := hT.top_orders.1
  have ha := pow_ne_zero n hne
  obtain ⟨B,W,hw,h₀,_,hj,hx⟩ := t.expansion hP hr one_ne_zero one_ne_zero
    (e := 101) (by decide) (N := 900) (by decide)
  have hv (i : ℕ) (hi : i ≤ 98) : entry W i 35 = 0 ↔ i < 98 := by
    apply passage g.toBranch s t _ hi
    have hu := t.select one_ne_zero one_ne_zero rfl rfl hw h₀ hj (by decide)
      (by decide) hi (by decide) (by norm_num; omega) (SideVanish.light (by decide))
    simp only [map_one,one_mul] at hu
    exact hu
  have h₁ : X^98 ∣ slice W 35 := X_pow_dvd_iff.mpr fun i hi => by
    rw [slice_coeff]
    exact (hv i hi.le).mpr hi
  have h₂ : (slice W 35).coeff 98 ≠ 0 := by
    rw [slice_coeff]
    exact fun h => lt_irrefl _ ((hv _ le_rfl).mp h)
  obtain ⟨h₃,h₄⟩ := hx.ramified_order (by decide) (mul_ne_zero ha hne) (by decide : 98 < 900) h₁ h₂
  change 1*rootMultiplicity 0 (slice P (2*18)^n*slice P (2*18))+98 ≤
    1*rootMultiplicity 0 (slice R (2*18-1))+101 at h₄
  exact hT.single_strict (hT.only_center g.centered (by decide)) hr ha h₃ (by omega)
    (by decide : 0 < 3) (by decide)

end J2.Eight378
