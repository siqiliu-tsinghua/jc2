module

public import J2.Approx.Terminal
public import J2.Poles.Three
public import J2.Poles.Unit
public import J2.OneFifty.Endgame
public import J2.OneSeventyFive.Triple
public import J2.GD.Light
public import J2.Path.Crossing

/-! # The fifth root lifts past the first nontrivial coefficient of the triple root -/

@[expose] public section
noncomputable section
namespace J2.OneSeventyFive
open Polynomial Residue Poles
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q R H : Plane K} {f g : Polynomial K} {z t w J : K} {q : ℕ}

abbrev Fifth (P Q R : Plane K) (f : Polynomial K) (J : K) :=
  Data 5 7 5 4 5 1 P Q R f J

theorem light_order (h : Fifth P Q R f J) (hz : f.rootMultiplicity z = 1)
    (hr : PowerRow 5 P q g) (hq : q < 9) : 4 ≤ g.rootMultiplicity z := by
  have hp : Starts (center z P) (5*1) := row_center_starts
    (h.first.trans_ne (pow_ne_zero _ h.monic.ne_zero)) (by
      rw [h.first,order_pow h.monic.ne_zero,hz])
  obtain ⟨U,path,hs,hb⟩ := GD.light_lower (E := 25) (F := 35) (c := 4)
    hp (by decide) (by decide) (h.centered z) h.jn (by decide +kernel)
  have := hr.order (by decide) (by decide) path hs hb (by decide)
  omega

theorem fifth (h : Fifth P Q R f J)
    (ht : t ≠ 0) (hw : w ≠ 0) (htw : t ≠ w)
    (h₀ : f.rootMultiplicity 0 = 1) (h₁ : f.rootMultiplicity t = 1)
    (h₂ : f.rootMultiplicity w = 3) : False := by
  obtain ⟨U,V,path,hc,hh⟩ := (h.chart h₂ (by decide)).forced (a := 8) (b := 5)
    (by decide +kernel) (by decide) (by decide)
  have lift : ∃ S, border S = f ∧ Level (dir 1 1) S 5 ∧ x K^9 ∣ P-S^5 := by
    refine Approx.lift (by decide) h.monic.ne_zero h.degree h.first h.table.first ?_
    intro q g hq hr hd
    have h₃ := light_order h h₀ hr hq
    have h₄ := light_order h h₁ hr hq
    have h₅ := hr.order (by decide) (by decide) path hc.first hh.first (by decide)
    have h₆ := three_orders hr.nz ht.symm hw.symm htw
    have h₇ : 12 ≤ g.rootMultiplicity w := by omega
    rw [three_exact h.monic h.degree ht hw htw h₀ h₁ h₂,mul_pow,mul_pow,
      ← pow_mul,← pow_mul,← pow_mul]
    exact three_dvd hr.nz ht hw htw h₃ h₄ h₇
  obtain ⟨S,_,_,hs⟩ := lift
  have hz := path.vanish hs hc.first hh.first hh.coprime hh.ap (by decide) (by decide)
    (by decide) (by decide) (i := 10) (by decide) (by decide)
  obtain ⟨G,hg,hgn⟩ := order_factor h.monic.ne_zero w
  rw [h₂] at hg
  have he := hh.endForm hc path h.first h.second (h.centered w) hg (d := 1) rfl (by decide) rfl
  exact needs_ten he hgn (by norm_num [h.jn]) hz

theorem exclude125 (h : Branch P Q H z 25 5 7 20 5 5 1 5 4 3) : False := by
  obtain ⟨L,_,ho,hz⟩ := h.positions
  have hm := h.corners ho hz
  rw [show (Sieve.Edge.mk 20 5 5 1 5 4 3).corners 5 7 = [(0,[3,1])] by decide +kernel,
    List.mem_singleton,Prod.mk.injEq] at hm
  have hd : L.natDegree = 4 := by rw [← Opposite.masses_total,hm.2]; rfl
  obtain ⟨t,_,ht⟩ := (Opposite.masses_mem (a := 1) L).mp (by simp [hm.2])
  have ht₀ : t ≠ 0 := by
    intro he
    rw [he,rootMultiplicity_eq_zero ho.orbits.nz] at ht
    omega
  have ht' : t ≠ z^5 := fun he => by rw [he,hz] at ht; omega
  obtain ⟨U,V,W,F,J,g,hw,h₀,hf⟩ := input_column h (γ := 6) rfl rfl
  rw [h.column_mass ho,hd] at h₀
  obtain ⟨P',Q',R',u⟩ := g.unit (by decide) (by decide) (by omega) (by omega)
    (by intro i h₁ h₂; omega)
  apply fifth u ht₀ (pow_ne_zero 5 h.root_ne) ht' h₀ _ hw
  change F = GD.unitLeading (col H) at hf
  rw [hf,(h.column_positions ho).order ht₀,pow_one,ht]

end J2.OneSeventyFive
