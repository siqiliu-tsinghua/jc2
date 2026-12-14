module

public import J2.TwoFifty.Satellite
public import J2.NinetyNine.EightScale

/-! # Approximating the octuple point by both a fourth power and a square -/

@[expose] public section
noncomputable section
namespace J2.TwoFifty
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R : Plane K} {f g : Polynomial K} {J w : K}

structure Eight (P Q R : Plane K) (f : Polynomial K) (J w : K) : Prop extends
    Four P Q R f J where
  nz : w ≠ 0
  origin : f.rootMultiplicity 0 = 2
  heavy : f.rootMultiplicity w = 8
  level : Level (dir 1 1) P 40

omit [CharZero K] in
theorem Eight.dvd (e : Eight P Q R f J w) {j : ℕ} (h₀ : j*2 ≤ g.rootMultiplicity 0)
    (hw : j*8 ≤ g.rootMultiplicity w) : f^j ∣ g := by
  apply NinetyNine.Eight.dvd_orders (pow_ne_zero _ e.monic.ne_zero)
  intro z
  rw [order_pow e.monic.ne_zero]
  by_cases hz : z = 0
  · rwa [hz,e.origin]
  by_cases hn : z = w
  · rwa [hn,e.heavy]
  have ht := three_orders e.monic.ne_zero hn hz e.nz
  rw [e.degree,e.origin,e.heavy] at ht
  rw [show f.rootMultiplicity z = 0 by omega,mul_zero]
  exact Nat.zero_le _

omit [CharZero K] in
theorem Octuple.power (o : Octuple P Q H) :
    ∃ g : Polynomial K, g.natDegree = 8 ∧ border (lower P) = g^4 := by
  obtain ⟨_,hd,⟨a,ha,hf⟩,_⟩ := o.split.normalized o.tie
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq a (by decide : 0 < 4)
  have hn : u ≠ 0 := by rintro rfl; simp [← hu] at ha
  exact ⟨C u*GD.unitLeading (col H),by rw [natDegree_C_mul hn,hd],
    by rw [lower,hf,mul_pow,← map_pow,hu]⟩

theorem Eight.fourth (e : Eight P Q R f J w) (o : Octuple (center w P) (center w Q) H) :
    ∃ T, x K^35 ∣ lower (center w P)-T^4 := by
  obtain ⟨g,hg,h₈⟩ := o.power
  obtain ⟨A,hA⟩ := light e.toData e.origin 4
  have hU : PowerContact 4 P w (4*8) 1 3 (center w P) :=
    ⟨o.chart.first,o.tie.first,fun hr => hr.at_center _⟩
  have lift : ∃ S, border S = f ∧ Level (dir 1 1) S 10 ∧ x K^16 ∣ P-S^4 := by
    apply Approx.lift (by decide) e.monic.ne_zero e.degree e.first e.level
    intro i L hi hR hd
    have h₁ := hA.order hR (by decide) (by decide) (by decide)
    have h₂ := hU.order hR (by decide) (by decide) (by decide)
    have hs := Cover.two_orders hR.nz e.nz
    have hc : 24 ≤ L.rootMultiplicity w := by
      by_contra! hc
      obtain ⟨u,M,hM,hm,hm'⟩ := hU.descend hR (by decide) (by decide) (by decide)
        (by omega) hg h₈
      have := o.size_four hM (by omega)
      omega
    exact e.dvd (by omega) hc
  obtain ⟨S,_,_,hS⟩ := lift
  have hd : x K^16 ∣ center w P-(center w S)^4 := by
    simpa only [center,map_pow,map_sub,subst_x] using map_dvd (center w) hS
  apply Approx.focus_lift (a := 1) (b := 3) (by decide) (by decide) o.chart.first o.tie.first
    (by decide) (by decide) hg h₈ hd
  intro i L hL hdd
  by_contra! h'
  have := o.size_four hL (by omega)
  omega

theorem Eight.square (e : Eight P Q R f J w) (o : Octuple (center w P) (center w Q) H) :
    ∃ T, x K^52 ∣ lower (center w P)-T^2 := by
  obtain ⟨g,hg,h₈⟩ := o.power
  obtain ⟨A,hA⟩ := light e.toData e.origin 2
  have hU : PowerContact 2 P w (2*16) 1 3 (center w P) :=
    ⟨o.chart.first,o.tie.first,fun hr => hr.at_center _⟩
  have hd : (g^2).natDegree = 16 := by rw [natDegree_pow,hg]
  have h₈' : border (lower (center w P)) = (g^2)^2 := by rw [h₈,← pow_mul]
  have lift : ∃ S, border S = f^2 ∧ Level (dir 1 1) S 20 ∧ x K^24 ∣ P-S^2 := by
    apply Approx.lift (by decide) (e.monic.pow 2).ne_zero (by rw [natDegree_pow,e.degree])
      (by rw [e.first,← pow_mul]) e.level
    intro i L hi hR hdeg
    have h₁ := hA.order (m := 4) hR (by decide) (by decide) (by decide)
    have h₂ := hU.order hR (by decide) (by decide) (by decide)
    have hs := Cover.two_orders hR.nz e.nz
    have hc : 16 ≤ L.rootMultiplicity w := by
      by_contra! hc
      obtain ⟨u,M,hM,hm,hm'⟩ := hU.descend hR (by decide) (by decide) (by decide)
        (by omega) hd h₈'
      have := o.size_two hM (by omega)
      omega
    rw [← pow_mul]
    exact e.dvd (by omega) hc
  obtain ⟨S,_,_,hS⟩ := lift
  have hS' : x K^24 ∣ center w P-(center w S)^2 := by
    simpa only [center,map_pow,map_sub,subst_x] using map_dvd (center w) hS
  apply Approx.focus_lift (a := 1) (b := 3) (n := 2) (m := 16) (by decide) (by decide)
    o.chart.first o.tie.first (by decide) (by decide) hd h₈' hS'
  intro i L hL hdd
  by_contra! h'
  have := o.size_two hL (by omega)
  omega

end J2.TwoFifty
