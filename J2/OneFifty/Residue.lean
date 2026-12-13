module

public import J2.OneFifty.Heavy

/-! # The coefficient of order 71 and its two half-slope contributions -/

@[expose] public section
noncomputable section
namespace J2
open Polynomial Residue

variable {K : Type*} [Field K] {P Q U V R W : Plane K} {m N i r s c k p : ℕ} {z w v J : K}
  {f : Polynomial K}

theorem Residue.Value.power_shifts (h : Value P (Q^p) m N i v) (hm : 0 < m)
    (path : Shifts r s c k P Q U V) : Value U (V^p) m N i v := by
  induction path with
  | refl => exact h
  | push _ t _ _ _ ih => simpa only [map_pow] using ih.shift hm t.ap _

namespace OneFifty

variable [CharZero K] [IsAlgClosed K]

omit [CharZero K] [IsAlgClosed K] in
theorem table_cube (h : Input P Q R f J) :
    ∃ W, Table P (Q^3) W (2*10) (30*3) 6 := by
  apply table h.table.monic (by decide) (by decide) h.table.first
  exact (h.table.second.pow 3).mono (by decide)

theorem sharp (h : Input P Q R f J) (hw : Table P (Q^3) W (2*10) (30*3) 6)
    (he : entry W 71 19 ≠ 0) : ∃ S, Approx P S 10 :=
  Table.sharp_root (m := 10) (n := 30) (G := 100) (H := 150) (d := 355)
    h.table hw (by decide) h.source (by decide) (by decide) (by decide)
      (by decide) he (by decide) (by decide) (by decide)

theorem focus (h : Input P Q R f J) (hw : f.rootMultiplicity w = 6)
    (h₀ : f.rootMultiplicity 0 = 2) (ht : Table P (Q^3) W (2*10) (30*3) 6)
    (he : entry W 71 19 = 0) :
    Vanishes (center w P) ((center w Q)^3) 12 160 71 := by
  obtain ⟨_,_,V,v,_,_,_,_,hh,_,hs,eq⟩ :=
    (ht.forward 160).at_root h.first h.monic h.degree hw (by decide) (by decide)
      (by decide) (by decide : 71 < 160)
  have hv : entry V 71 (2*(10-6)-1) = 0 := by
    by_contra hn
    obtain ⟨u,k,B,T,hk,hle,hu,hp,hb,hr,hn'⟩ := hh.local_pole (by decide) (by decide) hn
    rw [h.first,order_pow h.monic.ne_zero] at hp
    have hk' : k ≤ 4 := by
      by_cases hz : u = 0
      · rw [hz,h₀] at hp; omega
      have hne : u ≠ w := fun he => by rw [he,hw] at hp; omega
      have hne' : (0:K) ≠ w := fun he => by rw [← he,h₀] at hw; omega
      have hx := three_orders h.monic.ne_zero hz hne hne'
      rw [h.degree,h₀,hw] at hx
      omega
    have hx := hb.power_weight hk hr (by decide) hn' ((h.source.power 3).centered u) (by omega)
    omega
  rw [he,hv,add_zero] at eq
  rw [← eq,map_pow] at hs
  exact hs

omit [IsAlgClosed K] in
theorem Heavy.half (h : Heavy P Q z) (hv : Vanishes P (Q^3) 12 160 71) :
    Vanishes (center z (child P)) ((center z (second Q))^3) 6 160 99 := by
  obtain ⟨B,T,hb,hb₀,ht⟩ := hv
  have hu := hb.zoom (by decide) hb₀ h.tie.ap h.tie.bp h.tie.first
    (by decide : 1*(2*6)+(54+160) ≤ 2*160)
  have hq : Bound (inward 1 2) Q (-↑(18:ℕ)) := h.tie.second
  rw [map_pow,zoom_eq (a := 1) (b := 2) hq,mul_pow,← pow_mul] at hu
  obtain ⟨S,hs,he⟩ := Piece.unpad (n := 54) (N := 160) hu
  have ht' : entry S 99 (6+6-1) = 0 := by
    rw [← entry_pad S 99 (6+6-1) 54,← he,
      show (99+54:ℕ) = 2*71+1*(12-1) from rfl,entry_zoom 1 (by decide : 0 < 2),ht]
  have hd : (border (child P)).natDegree = 6+6 := by
    obtain ⟨g,hg,hg'⟩ := h.square
    rw [hg',natDegree_pow,hg]
  have hm : mirror (second Q ^ 3) = second Q ^ 3 := by rw [map_pow,h.symm.2]
  obtain ⟨A,D,ha,ha₀,hd₀⟩ := Piece.mirror_split (m := 6) hs (by decide) hd
    h.symm.1 hm h.nz h.order (by decide) (by decide) (by decide) ht'
  have h' := ha.shift z
  rw [map_pow] at h'
  refine ⟨_,_,h',?_,?_⟩
  · rw [border_center,ha₀,pow_comp,sub_comp,X_comp,C_comp,add_sub_cancel_right]
  · rw [shift_entry ha.low (by decide),hd₀]

end OneFifty
end J2
