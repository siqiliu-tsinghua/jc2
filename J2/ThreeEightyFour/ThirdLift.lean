module

public import J2.ThreeEightyFour.ThirdOrbit
import J2.TwoHundred.Seven.Reverse

/-! # Lifting the fourth root up to the simultaneous quadruple splits -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Sixteenths
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V W H T B : Plane K} {z J u δ : K} {f g F G L : K[X]}
    {m i q : ℕ} {E : ℕ → Plane K → Plane K → Plane K}

namespace ColumnAt

variable (hm : m = 4 ∨ m = 8) (h : ColumnAt m P Q f J)
include hm h

omit [IsAlgClosed K] [CharZero K] in
theorem even (w : K) : 2 ∣ f.rootMultiplicity w := by
  have := h.index.dvd (by omega) w
  rcases hm with rfl|rfl <;> omega

theorem small (hz : f.rootMultiplicity z = 2) (hq : q ≤ 3*m-1) (hr : PowerRow 4 P q G) :
    3 ≤ G.rootMultiplicity z := by
  have hx := h.index.light_power (L := 2*m) (m := 1) (by omega) h.toFace hz
    (by decide) (by omega) (by omega)
    (by intro d hd hd' hd'';rcases hm with rfl|rfl <;> omega)
    (by decide) (by decide) rfl hr
  rcases hm with rfl|rfl <;> omega

theorem large (h₀ : f.rootMultiplicity 0 = 2) (hz : f.rootMultiplicity z = 4)
    (hq : q ≤ 3*m-1) (hr : PowerRow 4 P q G) :
    5 ≤ G.rootMultiplicity z ∧ (q < 3*m-1 → 6 ≤ G.rootMultiplicity z) := by
  obtain ⟨U,V,H,s⟩ := third hm h h₀ hz
  have hx := hr.order (m := 2) (by decide) (by decide) s.path s.chart.first s.tie.first s.tie.bp
  rcases hm with rfl|rfl <;> omega

theorem lift (h₀ : f.rootMultiplicity 0 = 2) (hl : ∀ z : K, f.rootMultiplicity z ≤ 4)
    (hp : Level (dir 1 1) P (2*(4*m))) :
    ∃ (g : K[X]) (T B : Plane K), g.Monic ∧ g.natDegree = 2*m ∧ f = g^2 ∧
      Level (dir 1 1) T (2*m) ∧ P-T^4 = x K^(3*m-1)*B := by
  obtain ⟨g,hg,hf⟩ := monic_pow_of_orders h.monic (by decide : 0 < 2) (even hm h)
  have hd := h.degree
  rw [hf,natDegree_pow] at hd
  have dg : g.natDegree = 2*m := by omega
  have h₁ : border P = g^4 := by rw [h.first,hf,← pow_mul]
  have h₂ : Level (dir 1 1) P (4*(2*m)) := by rwa [show 4*(2*m) = 2*(4*m) by omega]
  have test {q : ℕ} {G : K[X]} (hq : q < 3*m-1) (hr : PowerRow 4 P q G)
      (_ : q+G.natDegree ≤ 4*(2*m)) : g^3 ∣ G := by
    apply GD.dvd_of_orders (hg.pow 3).ne_zero
    intro z
    rw [order_pow hg.ne_zero]
    have ho : f.rootMultiplicity z = 2*g.rootMultiplicity z := by
      rw [hf,order_pow hg.ne_zero]
    have := hl z
    by_cases h₂ : f.rootMultiplicity z = 2
    · have := small hm h h₂ hq.le hr
      omega
    by_cases h₄ : f.rootMultiplicity z = 4
    · have := (large hm h h₀ h₄ hq.le hr).2 hq
      omega
    omega
  obtain ⟨T,_,ht,B,he⟩ := Approx.lift (by decide : 1 < 4) hg.ne_zero dg h₁ h₂ test
  exact ⟨g,T,B,hg,dg,hf,ht,he⟩

theorem conflict (h₀ : f.rootMultiplicity 0 = 2) (hz : f.rootMultiplicity z = 4)
    (hl : ∀ z : K, f.rootMultiplicity z ≤ 4) (hp : Level (dir 1 1) P (2*(4*m))) : False := by
  obtain ⟨g,T,B,hg,dg,hf,hT,hB⟩ := lift hm h h₀ hl hp
  obtain ⟨E,F,e,ht,hL⟩ := h.index.witness
  have hβ : -32*J/3 ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) h.jn) (by norm_num)
  have response (w : K) (hw : f.rootMultiplicity w = 4) :
      amplitude F 14 w * amplitude (border B) 5 w ^ 3 =
        (-32*J/3)*amplitude f 4 w ^ 7 := by
    obtain ⟨U,V,H,s⟩ := third hm h h₀ hw
    exact s.response hm h hw hB e ht hL
  have hn : border B ≠ 0 := by
    obtain ⟨A,ha,hn⟩ := order_factor h.monic.ne_zero z
    rw [hz] at ha
    have hr := response z hz
    rw [amplitude_factor ha] at hr
    intro he
    exact (mul_ne_zero hβ (pow_ne_zero 7 hn)) (hr.symm.trans (by simp [amplitude,he]))
  have hr : PowerRow 4 P (3*m-1) (border B) := ⟨by omega,hn,T,B,hB,rfl⟩
  have dt := hT.pow 4
  rw [← mul_assoc,← Nat.cast_mul,show 4*(2*m) = 2*(4*m) by omega] at dt
  have dw := hp.sub dt
  rw [hB] at dw
  have db := Bound.first_row dw hn
  have dF : F.natDegree = 14*m := by
    have := hL.degree
    rw [h.degree] at this
    rcases hm with rfl|rfl <;> omega
  have oF (w : K) : 2*F.rootMultiplicity w = 7*f.rootMultiplicity w := by
    have := hL.orders (by omega) w
    rcases hm with rfl|rfl <;> omega
  obtain ⟨S,hs⟩ := h.clock
  apply clock_conflict (D := F*(border B)^3) (by omega) hs hg dg hf h₀ hl hβ
  · apply natDegree_mul_le.trans
    rw [natDegree_pow,dF]
    omega
  · intro w hw
    have := small hm h hw le_rfl hr
    have := oF w
    rw [← le_rootMultiplicity_iff (mul_ne_zero ht.ne (pow_ne_zero 3 hn)),
      rootMultiplicity_mul (mul_ne_zero ht.ne (pow_ne_zero 3 hn)),order_pow hn]
    omega
  intro w hw
  have := (large hm h h₀ hw le_rfl hr).1
  have := oF w
  obtain ⟨M,hM⟩ := (le_rootMultiplicity_iff ht.ne).mp (by omega : 14 ≤ F.rootMultiplicity w)
  obtain ⟨N,hN⟩ := (le_rootMultiplicity_iff hn).mp (by omega : 5 ≤ (border B).rootMultiplicity w)
  have he : F*(border B)^3 = (X-C w)^29*(M*N^3) := by rw [hM,hN];ring
  refine ⟨⟨_,he⟩,?_⟩
  have hh := response w hw
  rw [amplitude_factor hM,amplitude_factor hN] at hh
  rw [amplitude_factor he,eval_mul,eval_pow,hh]

end ColumnAt

end J2.ThreeEightyFour.Sixteenths
