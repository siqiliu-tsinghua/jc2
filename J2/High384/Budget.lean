module

public import J2.High384.Slopes
public import J2.ExtraTwentyThree.Focus
public import J2.RationalMinors.Cap
public import J2.RationalMinors.Extreme
public import J2.RationalMoment.Sharp
public import J2.Residue.Horizontal
public import J2.Transfer.Infinity

/-! # The second principal minor has no poles at the other horizontal roots -/

@[expose] public section
noncomputable section
namespace J2.High384
open Polynomial Poles Residue
open scoped Classical

open Minors
open ExtraTwentyThree (second_det)
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q B R G T H U V : Plane K} {A f g : K[X]} {z w J a b t : K}
    {D M k i j m n q l d N : ℕ} {L : ℕ → K[X]}

def Visible (N i D M : ℕ) (g : K[X]) (z : K) : Prop :=
  ∀ {U V B : Plane K} {J : K} {L : ℕ → K[X]},
    Face 2 3 D 2 32 U V g J →
    Minors.Table (center z U) (center z V) B 64 N 1 L →
    border B = border (center z U) →
    RationalMinors.Cap 64 (2*M) 3 D N 1 L →
    X^i ∣ (principal L 2).det ∧ (principal L 2).det.coeff i ≠ 0

private theorem regular (g : Routed P Q H z 2 3 96 32 M 32 3 1 D 2 k ⟨M,d,[]⟩)
    (hc : (M = 88 ∧ D = 8) ∨ (M = 80 ∧ D = 16)) (h : Horizontal P Q T 2 3 96 32)
    (ha : a ≠ 0) (hj : Keller (MvPolynomial.C a*P) V)
    (hp : Bound (axis 1) (MvPolynomial.C a*P) 64)
    (ho : ∀ t, (slice (MvPolynomial.C a*P) 64).rootMultiplicity t = 2*(row T).rootMultiplicity t)
    (hn : A*slice (MvPolynomial.C a*P) 64 ≠ 0)
    (ht : RationalMinors.Rows (MvPolynomial.C a*P) V 64 1 A L)
    (hd : (principal L 2).det ≠ 0) (t : K) (ht' : t ≠ 0) :
    2*(A*slice (MvPolynomial.C a*P) 64).rootMultiplicity t ≤
      (principal L 2).det.rootMultiplicity t := by
  have hb := other g hc h ht'
  have he := ho t
  by_cases hu : (row T).rootMultiplicity t = 8
  · let r := (A*slice (MvPolynomial.C a*P) 64).rootMultiplicity t
    have hh (j : ℕ) (hh : j ≤ 2) : (X-C t)^r ∣ L j := by
      obtain ⟨S,hS,hL⟩ := ht j hh
      rw [← hL]
      by_cases hz : slice S 63 = 0
      · rw [hz]
        exact dvd_zero _
      apply (le_rootMultiplicity_iff hz).mp
      unfold r
      rw [rootMultiplicity_mul hn]
      rcases light g.toBranch (by omega) h hu ha with h₁|⟨h₁,h₂⟩
      · exact hS.regular_at_limit (d := 3) (E := 16) hp hj (right_ne_zero_of_mul hn) hz
          (by decide) (by omega) (by decide) (by omega) h₁ (by intro; omega)
      exact hS.regular_at_limit (d := 2) (E := 32) hp hj (right_ne_zero_of_mul hn) hz
        (by decide) hh (by decide) (by omega) h₁ (fun _ => h₂)
    apply (le_rootMultiplicity_iff hd).mpr
    rw [second_det,show 2*r = r+r by omega,pow_add]
    exact dvd_sub (mul_dvd_mul (hh 0 (by decide)) (hh 2 (by decide)))
      (mul_dvd_mul (hh 1 (by decide)) (hh 1 (by decide)))
  have := ht.finite hj hp hn (by decide) hd (z := t) (by omega)
  omega

theorem blocked (g : Routed P Q H z 2 3 96 32 M 32 3 1 D 2 k ⟨M,d,[]⟩)
    (hc : (M = 88 ∧ D = 8) ∨ (M = 80 ∧ D = 16)) (hi : 2*D < i)
    (hvis : Visible N i D M (GD.unitLeading (col H)) (z^3)) : False := by
  obtain ⟨a,b,J,ha,hb,hf⟩ := Cover.face_coordinates g.toBranch
  obtain ⟨T,h⟩ := g.centered.toNormal.horizontal_data
  obtain ⟨hn,hd,ho⟩ := h.top_orders
  have hw : J2.mixed 3 1 = dir (-1) 3 := by funext i; fin_cases i <;> simp
  have hu : Bound (J2.mixed 3 1) P (↑(2*D:ℕ)) := g.leading_left.bound
  have hv : Bound (J2.mixed 3 1) Q (↑(3*D:ℕ)) := g.leading_right.bound
  rw [hw] at hu hv
  let U := MvPolynomial.C a*P
  let V := MvPolynomial.C b*Q
  have hF : Face 2 3 D 2 32 (reindex (dir (-1) 3) (↑(2*D:ℕ)) 1 U)
      (reindex (dir (-1) 3) (↑(3*D:ℕ)) 1 V) (GD.unitLeading (col H)) J := by
    unfold U V
    rw [reindex_C_mul,reindex_C_mul,← hw]
    exact hf
  have hJ : Keller U V := by
    obtain ⟨c,hc',hj⟩ := g.minimal.keller
    refine ⟨a*(b*c),mul_ne_zero ha (mul_ne_zero hb hc'),?_⟩
    unfold U V
    rw [jac_C_mul_left,jac_C_mul_right,hj,map_mul,map_mul]
  have hp : Bound (axis 1) U 64 := (h.minimal.horizontal h.left).bound.C_mul a
  have hn' : slice P 64 ≠ 0 := hn
  have hne : slice U 64 ≠ 0 := by
    rw [slice_scale]; exact mul_ne_zero (C_ne_zero.mpr ha) hn'
  have hd' : (slice U 64).natDegree = 192 := by
    rw [slice_scale,natDegree_mul (C_ne_zero.mpr ha) hn',natDegree_C,zero_add]
    exact hd
  have ho' (t : K) : (slice U 64).rootMultiplicity t = 2*(row T).rootMultiplicity t := by
    rw [slice_scale,rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr ha) hn'),
      rootMultiplicity_C,zero_add]
    exact ho t
  have h₀ : (slice U 64).rootMultiplicity 0 = 2*M := by
    rw [ho',show (row T).rootMultiplicity 0 = M from h.order_zero g.centered]
  have hs : (slice (reindex (dir (-1) 3) (↑(2*D:ℕ)) 1 U) 64).eval 0 = 1 := by
    rw [slice_border,hF.first,← show ((GD.unitLeading (col H))^2).natDegree = 64 by
      rw [natDegree_pow,hF.degree],coeff_natDegree]
    exact (hF.monic.pow _).leadingCoeff
  obtain ⟨A,L,hn,hL⟩ := RationalMinors.rows (m := 64) (Q := V) hp (by decide) hne 1
  have hh := mul_ne_zero hn hne
  have ht : Bound (dir 1 1) U 256 := (total_bound g.degrees.left).C_mul a
  have hU : Bound (dir (-1) (↑(3:ℕ))) U (↑(2*D:ℕ)) := hu.C_mul a
  have hV : Bound (dir (-1) (↑(3:ℕ))) V (↑(3*D:ℕ)) := hv.C_mul b
  obtain ⟨hD,hz⟩ := hL.origin hp (by decide) hU hV hs hh (by decide : 2 ≤ 1+1) (n := N) (l := i)
    (by
      intro B R t he
      have hcap : RationalMinors.Cap 64 (2*M) 3 D N 1 R := RationalMinors.cap (m := 64) hJ hp (by decide) hU hV hs hne hd' (by decide)
        ht (by decide) (by
          intro t hn
          rw [ho']
          have := other g hc h hn
          omega) h₀ (e := D) (by omega) t he
      have tw := t.centered (by decide) (z^3)
      rw [show (principal R 2).det = (principal (fun j => Minors.mixed (z^3) R j 0) 2).det by
        rw [second_det,second_det]
        simp only [Minors.mixed]
        ring]
      exact hvis hF tw (by rw [border_center,border_center,he]; rfl) (hcap.centered t tw (by decide)))
  have hf := hL.infinity hJ hp (by decide) hh (by decide) hD (k := 3) hd' (by decide) ht (by decide)
  have hle := RationalMinors.single hh hD (h := 2) (n := 11) (by omega)
    (regular g hc h ha hJ hp ho' hh hL hD)
  omega

end J2.High384
