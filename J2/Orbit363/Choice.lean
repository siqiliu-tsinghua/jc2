module

public import J2.Orbit363.Middle
public import J2.NinetyNine.EightSupport

/-! # The exterior alternatives at slopes three and one -/

@[expose] public section
noncomputable section
namespace J2.Orbit363
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v : K} {i j k l m n d N p q D c r s M : ℕ} {w : Weight} {L : ℤ}
variable {A B T : K[X]} {α β γ δ c₀ z₁ : K} {S W : Plane K}
variable [CharZero K] [IsAlgClosed K]

namespace Sheet
variable (h : Sheet P Q R f J)
include h

omit [IsAlgClosed K] [CharZero K] in
theorem turn {U V T : Plane K}
    (hu : U = subst (x K) (shiftY 3 z) P)
    (hv : Sheet U V T f J) (a : K) :
    (border (back U)).rootMultiplicity a = (border (back P)).rootMultiplicity (a+z) := by
  have hn := (h.table.monic.invert h.table.first).border_ne
  subst U
  rw [back,invert,reindex_shear (by decide),border_center,order_comp hn (by simp)]
  simp
  rfl

theorem diagonal (hh : MonoRow (dir 1 3) P 66) : Level (dir 1 1) P 66 := by
  have hm : MonoAt (face (dir 1 3) (↑(66:ℕ)*3) P) 0 66 := hh
  have hp : Level (dir 1 3) P 66 := h.table.first
  by_contra hn
  have ht : Bound (dir 1 1) (face (dir 1 3) (↑(66:ℕ)*(dir 1 3) 1) P)
      (↑(66:ℕ)*(dir 1 1) 1) := by
    simpa [wt_idx] using (hm.top (dir 1 1)).bound
  obtain ⟨u,t,hu,ht',hb,d,hd,hlt⟩ := hp.next ht hn
  let v := blend (dir 1 3) (dir 1 1) u t
  have he : u*(↑(66:ℕ)*(dir 1 3) 1)+t*(↑(66:ℕ)*(dir 1 1) 1) = ↑(66:ℕ)*v 1 := by
    dsimp only [v,blend]; ring
  rw [he] at hb hd
  have hx : 0 < v 0 := by simp [v,blend]; omega
  have hy : v 0 < v 1 := by simp [v,blend]; omega
  have hz : v 1 < 3*v 0 := by simp [v,blend]; omega
  have hg : Gaps 3 (faceCol v (↑(66:ℕ)*v 1) P) := h.spaced hx hy hz (.inl rfl)
  obtain ⟨z,w,hw,he⟩ := h.middle hx hy hz hb
  have h₀ : z = 0 := by
    by_contra h'
    rw [he] at hg
    have h₂ : (C w*(X-C z)^66).coeff 66 ≠ 0 := by
      have hl := (monic_X_sub_C z).pow 66
      have hd : ((X-C z)^66).natDegree = 66 := by simp
      have ht := coeff_natDegree.trans hl.leadingCoeff
      rw [hd] at ht
      rw [coeff_C_mul,ht,mul_one]
      exact hw
    have := hg (coeff_second_power h' (by decide : 0 < 66) hw) h₂ (by decide)
    omega
  subst z
  have hf : PureCorner v P 0 66 0 := ⟨w,hw,by simpa [wt_idx] using he⟩
  have hd' : d ∈ (face v (wt v (idx 0 66)) P).support := by simpa [wt_idx] using hd
  rw [(pure_corner_zero hx.ne' hf).eq hd'] at hlt
  norm_num [wt_idx] at hlt

theorem choose :
    ∃ U V W, Sheet U V W f J ∧
      (Level (dir 1 1) U 66 ∨ (border (back U)).rootMultiplicity 0 = 44 ∧
        ∃ b : K, b ≠ 0 ∧ (border (back U)).rootMultiplicity b = 22) := by
  by_cases hp : ∃ z, PureRow (dir 1 3) P 66 z
  · obtain ⟨z,hz⟩ := hp
    obtain ⟨W,g⟩ := h.shear z
    exact ⟨_,_,_,g,.inl (g.diagonal (hz.translate h.table.first (by decide) (n := 3) rfl).2)⟩
  obtain ⟨_,z,hz,hd⟩ := outer_pole h.equation h.jn (c := 7) rfl h.orders.vertex
    (by decide) (by decide) (by decide) (by decide) (by decide) h.table.first hp
  change 0 < (faceCol (dir 1 3) 198 P).rootMultiplicity z at hz
  change (198-22:ℤ) ∣ (7-3)*(↑((faceCol (dir 1 3) 198 P).rootMultiplicity z):ℤ) at hd
  rw [← h.rim] at hz hd
  have hh := (order_le_degree (border (back P)) z).trans_eq h.degree_back
  have hx : (border (back P)).rootMultiplicity z = 44 := by omega
  obtain ⟨W,g⟩ := h.shear z
  have h₀ := h.turn (z := z) rfl g 0
  rw [zero_add,hx] at h₀
  have hg : Gaps 1 (border (back (subst (x K) (shiftY 3 z) P))) :=
    by intro i j _ _ h; omega
  obtain ⟨b,hb,hb',hl⟩ := hg.order_at_zero
    (g.table.monic.invert g.table.first).border_ne (by rw [h₀,g.degree_back]; decide)
  have := g.inherits b
  rw [g.degree_back] at hl
  exact ⟨_,_,_,g,.inr ⟨h₀,b,hb,by omega⟩⟩

end Sheet

end J2.Orbit363
