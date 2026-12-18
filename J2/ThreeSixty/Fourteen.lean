module

public import J2.Fourteen345.Angular
public import J2.RationalMinors.Box
public import J2.RationalMinors.Band
public import J2.Poles.Isolated
public import J2.Residue.AtFace
public import J2.Moment.BoxQuotient
public import J2.Path.Apply

/-! # The fourteenfold root with a horizontal complement of mass three -/

@[expose] public section
noncomputable section
namespace J2.ThreeSixty
open Polynomial Residue Poles
open scoped Classical

open Fourteen345
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R : Plane K} {z J : K} {f : K[X]}
variable {B S : Plane K} {i j : ℕ} {A : K[X]}

private theorem pick (h : Isolated 4 5 3 2 18 14 1 P Q f J)
    (t : Piece P (y K^j*Q) B S 72 128) (hb : border B = border P) (hi : i ≤ 5) :
    Value P (y K^j*Q) 56 128 i (entry S i 71) :=
  h.value t hb (by decide) (by decide) hi (by decide) (by decide) (by decide)

private theorem mark (g : Branch P Q H z 72 4 5 51 18 3 1 3 2 14)
    (h : Face 4 5 3 2 18 B S ((GD.unitLeading (col H)).comp (X+C (z^3))) J) :
    Isolated 4 5 3 2 18 14 1 B S ((GD.unitLeading (col H)).comp (X+C (z^3))) J :=
  isolated g (by decide) (by decide +kernel) h

private theorem pole (g : Branch P Q H z 72 4 5 51 18 3 1 3 2 14)
    (hp : Top (axis 1) P 72) (hr : Fraction P Q 72 A R) (ha : A*slice P 72 ≠ 0) :
    slice R 71 ≠ 0 ∧ (A*slice P 72).rootMultiplicity 0 ≤ (slice R 71).rootMultiplicity 0+3 := by
  obtain ⟨U,V,T,W,J,h,t,hb,hx⟩ := g.face_piece hp (by decide)
    (e := 6) rfl (N := 128) (by decide) hr
  have hm := mark g (h.translate (z^3))
  obtain ⟨f,g,u,w,c,s⟩ := site hm.toFace hm.root
  have hv (i : ℕ) (hi : i ≤ 5) : Value (center (z^3) U) (center (z^3) V) 56 128 i
      ((slice W 71).coeff i) := by
    rw [slice_coeff,← shift_entry t.low (by decide) (z^3)]
    simpa only [pow_zero,one_mul] using pick hm (j := 0) (B := center (z^3) T) (S := center (z^3) W)
      (by simpa only [pow_zero,one_mul] using t.shift (z^3))
      (by rw [border_center,hb,border_center]) hi
  have hd : X^3 ∣ slice W 71 := by
    refine X_pow_dvd_iff.mpr fun i hi => ?_
    exact (hv i (by omega)).early (by decide) s.tie.ap s.tie.bp
      s.tie.first s.tie.second (by omega) (by decide)
  have hn := s.nonzero (v := (slice W 71).coeff 3) (Or.inl rfl) (j := 0) rfl (s.leading rfl (by decide)
    (by simpa only [pow_zero,one_mul] using hv 3 (by decide)))
  obtain ⟨hn',ho⟩ := hx.ramified_order (by decide) ha (by decide : 3 < 128) hd hn
  exact ⟨hn',by norm_num at ho; omega⟩

omit [CharZero K] [IsAlgClosed K] in
private theorem no_band {M : ℕ → K[X]} (cap : RationalMinors.Cap 72 204 3 3 128 8 M)
    (h₀ : X^3 ∣ M 0) (ha : (M 0).coeff 3 ≠ 0)
    (hb : ∀ j, 0 < j → j ≤ 16 → X^5 ∣ M j)
    (hv : ∀ j, 2 ≤ j → j ≤ 4 → (M j).coeff 5 = 0) :
    (M 9).coeff 5 = 0 := by
  have hs (j : ℕ) (hmin : 2 ≤ j) (hmax : j ≤ 9) : (M j).coeff 5 = 0 := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      by_cases he : j ≤ 4
      · exact hv j hmin he
      obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      by_contra hn
      obtain ⟨hd,hne⟩ := RationalMinors.first_band (by decide : 3+1 < 5)
        h₀ ha (fun j hj hk => hb j hj (by omega)) (fun j hj hk => ih j hk hj (by omega)) hn
      have h₁ : 4 ≤ n := by omega
      have h₂ : n ≤ 8 := by omega
      apply hne
      apply cap (h := n+1) (i := 3+n*5) (n := (n+1)*3+(n+1)*(n+1)*3-(3+n*5))
        (by omega) (by omega) (by omega) _ _ hd <;> interval_cases n <;> decide
  exact hs 9 (by decide) le_rfl

theorem fourteen (g : Routed P Q H z 4 5 54 18 51 18 3 1 3 2 14 ⟨51,3,[]⟩) : False := by
  obtain ⟨U,V,J,B,M,g',t,hb,cap,hp,hq⟩ := RationalMinors.boxed g.toBranch g.centered rfl
    (by decide) (e := 3) rfl (N := 128) (by decide) 8 (z^3) (pole g.toBranch)
  have h := mark g.toBranch g'
  obtain ⟨f,g,u,w,c,s⟩ := site h.toFace h.root
  have hv (j i : ℕ) (hj : j ≤ 16) (hi : i ≤ 5) :
      Value U (y K^j*V) 56 128 i ((M j).coeff i) := by
    obtain ⟨S,hs,he⟩ := t j hj
    rw [← he,slice_coeff]
    exact pick h hs hb hi
  have hu (j i : ℕ) (hj : j ≤ 4) (hi : 3 < i) (ht : i ≤ 5) : (M j).coeff i = 0 := by
    have hx : (slice U 72).eval 0 = 1 := by
      rw [slice_border,h.first,← show (((GD.unitLeading (col H)).comp (X+C (z^3)))^4).natDegree = 72 by
        rw [natDegree_pow,h.degree],coeff_natDegree]
      exact (h.monic.pow _).leadingCoeff
    obtain ⟨E,S,hr,he,ho⟩ := hp.cutoff hq hx (by decide) (d := 3) rfl
      (j := j) (by omega) (by omega) h.equation (k := 1) (by decide)
      hi (t := 128) (by omega)
    exact ((hv j i (by omega) ht).unique (pick h hr he ht) (by omega)).trans ho
  have hz (j i : ℕ) (hj : j ≤ 16) (hi : i ≤ 5) (he : 5*i < 15+j) : (M j).coeff i = 0 := by
    have hh := hv j i hj hi
    rw [← pow_one V] at hh
    exact hh.early (by decide) s.tie.ap s.tie.bp s.tie.first (s.tie.second.ypow_mul j 1)
      (by omega) (by omega)
  have h₄ := hv 4 4 (by decide) (by decide)
  rw [hu 4 4 (by decide) (by decide) (by decide)] at h₄
  have h₅ := s.next_zero (by decide) (by decide) h₄
    (s.leading rfl (by decide) (hv 5 4 (by decide) (by decide)))
  have h₀ : X^3 ∣ M 0 := X_pow_dvd_iff.mpr fun i hi => hz 0 i (by decide) (by omega) (by omega)
  have ha := s.nonzero (Or.inl rfl) rfl (s.leading rfl (by decide)
    (hv 0 3 (by decide) (by decide)))
  have hdiv (j : ℕ) (hj : 0 < j) (hl : j ≤ 16) : X^5 ∣ M j := by
    refine X_pow_dvd_iff.mpr fun i hi => ?_
    by_cases h' : 5*i < 15+j
    · exact hz j i hl (by omega) h'
    by_cases hj' : j ≤ 4
    · exact hu j i hj' (by omega) (by omega)
    obtain ⟨rfl,rfl⟩ : j = 5 ∧ i = 4 := by omega
    exact h₅
  have hn := no_band cap h₀ ha hdiv (fun j _ hj => hu j 5 hj (by decide) le_rfl)
  have hg := hv 9 5 (by decide) le_rfl
  rw [hn] at hg
  obtain ⟨a,ha⟩ := Fourteen23.amp (A := border (Cluster.focus 1 5 56 U))
    (by rw [s.form.da]; decide) (X^(9+1)*border (Cluster.focus 1 5 70 V))
  exact s.nonzero (Or.inr rfl) rfl ha (s.next_zero (by decide) (by decide) hg ha)

end J2.ThreeSixty
