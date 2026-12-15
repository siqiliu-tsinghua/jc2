module

public import J2.Eighteen.Frame
public import J2.Poles.BridgeJet

/-! # The reversed residue vanishes at index 26 and reaches equality at index 25 -/

@[expose] public section
noncomputable section
namespace J2.Eighteen
open Residue Poles

variable {K : Type*} [Field K] {P Q H R U V B W : Plane K} {v w J z a b : K}
    {i j k m n l d c N : ℕ}
variable [CharZero K] [IsAlgClosed K]

theorem guide (hm : MonicY P m) (hp : Level (dir 1 1) P m)
    (hq : border Q ≠ 0) (hk : (border P).rootMultiplicity 0 = k)
    (ht : 0 < k) (hk' : k < m) (hn : J ≠ 0) (he : (d:ℤ) = m+(n:ℤ)-3)
    (hj : localJac m n P Q = MvPolynomial.C J*x K^d) : Level (dir 1 1) Q n := by
  have hd := hm.border_degree
  have hv := hm.border_top
  have h₀ : border P ≠ 0 := hm.border_monic.ne_zero
  have hg : Tall P (↑m) 3 (border P) :=
    ⟨by omega,by decide,layer_border rfl h₀ _,
      not_full_of_order h₀ (z := 0) (by omega) (by omega),by rw [hd]; omega⟩
  have hu := (hg.outer (layer_border rfl hq (↑n)) hn he hj).1
  have hw : Guides P (↑(m*1:ℕ)) Q (↑(n*1:ℕ)) (↑(n*1:ℕ)) := by simpa using hu
  rw [border_coeff] at hv
  exact hw.bound_at (l := 1) (by omega) (by decide)
    (MvPolynomial.mem_support_iff.mpr (hv.trans_ne one_ne_zero))
    (fun hz => hq (by rw [hz,map_zero])) hp

namespace Frame

variable (h : Frame P Q)
include h

omit [CharZero K] [IsAlgClosed K] in
theorem ord : (border P).rootMultiplicity 0 = 36 := by rw [row_order_zero,h.chart.first.ord]

omit [CharZero K] [IsAlgClosed K] in
theorem other : (border Q).rootMultiplicity 0 = 54 := by rw [row_order_zero,h.chart.second.ord]

theorem levels : Level (dir 1 1) P 48 ↔ Level (dir 1 1) Q 72 := by
  obtain ⟨J,hn,hj⟩ := h.chart.equation
  constructor
  · intro hp
    exact guide h.mp hp h.chart.second.ne h.ord (by decide) (by decide) hn
      (by decide : ((117:ℕ):ℤ) = ↑(48:ℕ)+↑(72:ℕ)-3) hj
  intro hq
  apply guide h.mq hq h.chart.first.ne h.other (by decide) (by decide) (neg_ne_zero.mpr hn)
    (by decide : ((117:ℕ):ℤ) = ↑(72:ℕ)+↑(48:ℕ)-3)
  change localJac 48 72 P Q = MvPolynomial.C J*x K^117 at hj
  norm_num
  rw [← hj]
  unfold localJac
  ring

theorem reverse : Value P Q 36 300 26 0 := by
  obtain ⟨R,t⟩ := h.tables.1
  have hv := t.poly.concentrate (i := 26) (N := 300) (by decide : 0 < 36) (by decide : 0 < 12)
    (by decide) h.ord h.source (by decide) (by decide) (by decide)
  have hh : entry R 26 (48-1) = 0 := by
    by_contra hn
    have hs := t.source h.source (by decide) (by decide : 48+192 = 48*5) (by decide : 72+288 = 72*5)
    have ht := t.reverse_entry (by decide : 26+99+(48-1)*5 = 72*5)
    exact absurd ((t.reverse 500).global_weight (by decide) (by decide : 99+2*192 < 500)
      (ht.trans_ne hn) hs (by decide)) (by decide)
  rwa [slice_coeff,hh] at hv

open MvPolynomial

def Lower (A : Plane K → Plane K → Prop) :=
  ∃ U V, Frame U V ∧ A U V ∧ Level (dir 1 1) U 48 ∧ Level (dir 1 1) V 72

theorem lower (hv : ¬ Value P Q 36 300 25 0)
    (A : Plane K → Plane K → Prop) (ha : A P Q)
    (step : ∀ {U V : Plane K} {i : ℕ} (z : K), 1 < i → i ≤ 5 → A U V →
      A (subst (x K) (shiftY i z) U) (subst (x K) (shiftY i z) V)) :
    Lower A := by
  obtain ⟨R,t⟩ := h.tables.1
  have hr : entry R 25 (48-1) ≠ 0 := by
    intro he
    have hf := t.poly.concentrate (i := 25) (N := 300) (by decide : 0 < 36) (by decide : 0 < 12)
      (by decide) h.ord h.source (by decide) (by decide) (by decide)
    rw [slice_coeff,he] at hf
    exact hv hf
  obtain ⟨U,V,⟨g,hg⟩,hu⟩ := t.equality_lower (by decide) h.source (by decide)
    (G := 192) (H := 288) rfl rfl (by decide) hr (d := 100) (by decide) (by decide)
    (l := 1) rfl (fun U V => Frame U V ∧ A U V) ⟨h,ha⟩
    (fun z hi hi' g => ⟨g.1.shift z (by omega) hi',step z hi hi' g.2⟩)
    (k := 5) (by decide) le_rfl h.lp
  exact ⟨U,V,g,hg,hu,g.levels.mp hu⟩

end Frame

end J2.Eighteen
