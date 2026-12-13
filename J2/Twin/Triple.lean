module

public import J2.Twin.Double
public import J2.Twin.Quadratic

/-! # The first two tests at a triple root -/

@[expose] public section
noncomputable section
namespace J2.Twin
open MvPolynomial Poles Residue
variable {K : Type*} [Field K] {P Q U V T G : Plane K} {f g : Polynomial K}
    {z α J v : K}

variable [CharZero K] [IsAlgClosed K]

namespace Side
variable (h : Side P Q f J 5 4)
include h

theorem law (hz : f.rootMultiplicity z = 3) (hv : Moment P Q 1 6 v) :
    196*v^7*amplitude f 3 z^3 = 3*(2*J)^2 := by
  have ht := h.focus hz (by decide) (by decide) hv (by decide) (by
    intro t ht ht'
    have := Cover.two_orders h.monic.ne_zero ht
    rw [h.degree] at this
    rcases (show f.rootMultiplicity t = 1 ∨ f.rootMultiplicity t = 2 by omega) with h₁|h₂
    · rw [h₁]; exact h.light (by decide) (by decide) (by decide) _ _
    · rw [h₂]; exact h.double_delay h₂ (by decide) _)
  rw [one_mul] at ht
  obtain ⟨u,hu,hn⟩ := order_factor h.monic.ne_zero z
  rw [hz] at hu
  obtain ⟨A,B,R,hf,hd,hr,hv⟩ := (h.chart hz (by decide)).contribution
    h.first h.second (h.centered z) (by decide +kernel) (by decide : Nat.Coprime 3 2)
    (by decide) (d := 1) (by decide) (by decide) (by decide) (by decide) hu ht
  rw [amplitude_factor hu]
  simpa using hf.triple hn (by norm_num [h.jn]) hd hr hv

theorem occurs (hz : f.rootMultiplicity z = 3) (hv : Moment P Q 1 6 v) : v ≠ 0 := by
  intro he
  have hh := h.law hz hv
  rw [he,zero_pow (by decide : 7 ≠ 0),mul_zero,zero_mul] at hh
  exact (by norm_num [h.jn] : 3*(2*J)^2 ≠ 0) hh.symm

theorem witness (hc : ∀ z, f.rootMultiplicity z ≤ 3) (hv : Moment P Q 1 6 v) (hn : v ≠ 0) :
    ∃ t, f.rootMultiplicity t = 3 := by
  by_contra! hh
  exact hn (h.zero_six hc hv (fun z hz => absurd hz (hh z)))

theorem strong (hz : f.rootMultiplicity z = 3) (ht : ∀ w, w ≠ z → f.rootMultiplicity w ≤ 1) :
    ∃ δ : K, ∀ (G : Plane K) (v : K), Moment P Q G 9 v →
    (∀ T : Plane K, ∃ W, test 3 2 z δ T G = x K^6*W ∧ border W = Polynomial.X^2) → v ≠ 0 := by
  obtain ⟨U,V,path,h',t⟩ := (h.chart hz (by decide)).forced (by decide +kernel)
    (by decide : Nat.Coprime 3 2) (by decide)
  obtain ⟨δ,T,hw⟩ := path.carry
  refine ⟨δ,?_⟩
  intro G v hv hg he
  obtain ⟨W,hW,hm⟩ := hg (zoom 3 2 T)
  have hc := h.focus hz (by decide) (by decide) hv (by decide) (by
    intro w h₁ h₂
    have := ht w h₁
    rw [show f.rootMultiplicity w = 1 by omega]
    exact h.light (by decide) (by decide) (by decide) _ _)
  obtain ⟨g,hg,_⟩ := order_factor h.monic.ne_zero z
  rw [hz] at hg
  have hf := t.endForm h' path h.first h.second (h.centered z) hg (d := 1) rfl (by decide) rfl
  obtain ⟨R,hd,hr,hdiv⟩ := hw.leading hc (by decide) t.ap t.bp t.first t.second
    hW (by decide) (by decide) hf.da
  rw [hm] at hdiv
  exact hf.quadratic (by norm_num [h.jn]) hd (by rw [hr,he,zero_mul]) hdiv

end Side

omit [CharZero K] [IsAlgClosed K] in
theorem Front.triple_others (h : Front P Q f J) (hz : f.rootMultiplicity z = 3)
    (w : K) (hw : w ≠ z) : f.rootMultiplicity w ≤ 1 := by
  by_cases he : w = 0
  · rw [he,h.zero]
  have hn : z ≠ 0 := by intro hh; rw [hh,h.zero] at hz; contradiction
  have := three_orders h.monic.ne_zero he hw hn.symm
  rw [h.deg,h.zero] at this
  omega

omit [CharZero K] [IsAlgClosed K] in
theorem bound_unit : Bound (dir 1 1) (1 : Plane K) (↑(0:ℕ)) := by
  simpa using bound_C (dir 1 1) (1:K)

theorem Front.integral (h : Front P Q f J) (hp : Level (dir 1 1) P 20) (hq : Level (dir 1 1) Q 30)
    (hz : f.rootMultiplicity z = 3) (u : Away P Q U V T g α J 1 1 5 4 3) :
    ∃ w, g.rootMultiplicity w = 3 ∧ amplitude f 3 z^3 = amplitude g 3 w^3 := by
  obtain ⟨v,h₁,h₂⟩ := h.compare hp hq u bound_unit (by decide)
    (m := 0) (L := 1) (n := 0) (W := 1) (by simp) (by simp)
    (j := 6) (l := 6) rfl rfl (by decide) (by decide)
  have hv := h.side.occurs hz h₁
  obtain ⟨w,hw⟩ := u.side.witness u.cap h₂ hv
  refine ⟨w,hw,mul_left_cancel₀ (by norm_num [hv] : (196:K)*v^7 ≠ 0) ?_⟩
  rw [h.side.law hz h₁,u.side.law hw h₂,Nat.cast_one]; ring

theorem Front.half (h : Front P Q f J) (hp : Level (dir 1 1) P 20) (hq : Level (dir 1 1) Q 30)
    (hz : f.rootMultiplicity z = 3) (u : Away P Q U V T g α J 1 2 15 9 2) : False := by
  obtain ⟨v,h₁,h₂⟩ := h.compare hp hq u bound_unit (by decide)
    (m := 0) (L := 1) (n := 0) (W := 1) (by simp) (by simp)
    (j := 6) (l := 18) rfl rfl (by decide) (by decide)
  exact h.side.occurs hz h₁ (u.side.half u.cap h₂ (by decide))

end J2.Twin
