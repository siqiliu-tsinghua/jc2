module

public import J2.OneFortyFour.LocalNine
public import J2.TwoEightyEight.Eight
public import J2.Seven.Single
public import J2.Residue.RowPoles
public import J2.Path.RowSite
public import J2.TwoEightyEight.Table

/-! # The exact order of the residue at a ninefold root -/

@[expose] public section
noncomputable section
namespace J2.TwoEightyEight
open Polynomial Residue OneFortyFour

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R : Plane K} {z a J : K} {f W : Polynomial K}

theorem early_group {α β : K} {j : ℕ} (h : OneFortyFour.Group P Q z α β) (hj : J ≠ 0)
    (he : localJac 6 9 (child 18 P) (child 27 Q) = MvPolynomial.C J*x K^13)
    {B V : Plane K} (hw : Piece (child 18 P) (child 27 Q) B V 18 30)
    (hj' : j < 3) : entry V j 17 = 0 := by
  have hb : border B = X^16*(X-C z)^2 := by
    refine hw.border_of_degree (by decide) ((monic_X_pow 16).mul ((monic_X_sub_C z).pow 2))
      ?_ h.an ?_
    · rw [natDegree_mul (monic_X_pow 16).ne_zero ((monic_X_sub_C z).pow 2).ne_zero]
      simp
    · rw [h.first,mul_pow,← pow_mul]
  have hc := coprime_linear (v := (X-C z)) (z := 0) (by simp [h.nz])
  rw [map_zero,sub_zero] at hc
  obtain ⟨B₁,B₂,R₁,R₂,h₁,h₂,e₁,_,hs⟩ := hw.split (k := 16) (l := 2)
    (by decide) (by decide) (monic_X_pow _) (natDegree_X_pow _) ((monic_X_sub_C z).pow 2)
    (by simp) hb hc.pow (by omega : j < 30)
  have hz : entry R₂ j (2-1) = 0 := by
    by_contra hh
    have hj : Source (child 18 P) (child 27 Q) 6 9 2 := ⟨J,by norm_num; exact he⟩
    have := h₂.global_weight (by decide) (by omega : j+2*6 < 30) hh hj (by decide)
    omega
  rw [hz,add_zero] at hs
  have hv : Value (child 18 P) (child 27 Q) 16 30 j (entry R₁ j 15) := ⟨_,_,h₁,e₁,rfl⟩
  have t := Eightfold.tie (h.chart_of_eqn hj he)
  rw [hs]
  exact hv.early (by decide) t.ap t.bp t.first t.second (by omega) (by decide)

theorem early_nine {i : ℕ} (g : Chart P Q 2 3 12 3 9) (hi : i < 13)
    (h : Value P Q 18 75 i a) : a = 0 := by
  obtain ⟨U,V,path,ho⟩ := Stage.resolve_nine g
  have hv := h.shifts (by decide) path
  obtain ⟨J,hn,he⟩ := g.equation
  have hj := path.keep he
  rcases ho with ⟨t,a,α,β,hg⟩|⟨H,t,s,h₅⟩
  · have hw := hv.shift (by decide) (by decide : 0 < 1) t
    by_cases h₀ : i < 10
    · exact hw.early (by decide) (by decide : 0 < 1) (by decide : 0 < 1)
        (by simpa using hg.lowP) (n := 27) hg.lowQ (by omega) (by decide)
    obtain ⟨_,_,hp,hz⟩ := hw.next (by decide) (by decide : 0 < 1) (by decide : 0 < 1)
      (by simpa using hg.lowP) (n := 27) hg.lowQ (j := i-10) (M := 30) (by omega) (by decide)
    have ht : localJac 24 36 (subst (x K) (shiftY 1 t) U) (subst (x K) (shiftY 1 t) V) =
        MvPolynomial.C J*x K^57 := by
      norm_num at hj
      rw [localJac_subst_y,hj]; simp [shiftY,y]
    have hq := inward_source hg.lowP hg.lowQ ht
    norm_num at hq
    exact hz.symm.trans (early_group hg hn hq hp (by omega))
  exact hv.early (by decide) t.ap t.bp t.first t.second (by omega) (by decide)

theorem nine_pole {d : ℕ} (h : Branch P Q H z d 2 3 36 12 4 1 12 3 9)
    (hp : Top (axis 1) P 24) (hr : Fraction P Q 24 W R) (hd : W*slice P 24 ≠ 0) :
    slice R 23 ≠ 0 ∧ (W*slice P 24).rootMultiplicity 0 ≤ (slice R 23).rootMultiplicity 0+3 := by
  obtain ⟨U,V,T,S,J,hf,hw,hb,hx⟩ := h.face_piece hp (by decide) (e := 16)
    rfl (N := 75) (by decide) hr
  have ho := (GD.unit_order h.col_ne _).trans h.col_order
  have ht : (border T).rootMultiplicity (z^4) = 18 := by
    rw [hb,hf.first,order_pow hf.monic.ne_zero,ho]
  have hv (i : ℕ) (hi : i ≤ 13) :
      Value (center (z^4) U) (center (z^4) V) 18 75 i (entry S i 23) := by
    refine hw.select ht (by decide) (by decide) (by omega) hf.source ?_
    intro t hm _
    have hh := Cover.two_orders hf.monic.ne_zero hm
    rw [ho,hf.degree] at hh
    rw [hb,hf.first,order_pow hf.monic.ne_zero]
    refine ⟨by omega,?_⟩
    have := mul_le_mul_of_nonneg_right
      (show ((↑(2*12:ℕ):ℤ)+i-↑(3*12:ℕ)) ≤ 1 by omega)
      (Int.natCast_nonneg (2*(GD.unitLeading (col H)).rootMultiplicity t))
    rw [one_mul] at this
    omega
  have h₁ : X^13 ∣ slice S 23 := by
    refine X_pow_dvd_iff.mpr fun i hi => ?_
    rw [slice_coeff]
    exact early_nine (hf.chart ho (by decide)) hi (hv i hi.le)
  have h₂ : (slice S 23).coeff 13 ≠ 0 := by
    rw [slice_coeff]
    intro he
    have hz := hv 13 le_rfl
    rw [he] at hz
    exact nine_value (hf.chart ho (by decide)) hz
  obtain ⟨hn,hg⟩ := hx.ramified_order (by decide) hd (by decide : 13 < 75) h₁ h₂
  exact ⟨hn,by norm_num at hg; omega⟩

open Sieve

/-- The weights 3/43 cover both the primitive pole at 36 and the one at 44.
The window may vary as long as the sum of the bounds is below the required order. -/
theorem mixed_sites {m A a lo hi : ℕ} (hc : Centered P Q 2 3 A 12 m) (hm : 0 < m)
    (hl : lo ≤ 3*(A+12)) (hh : 3*(A+12) ≤ hi) (ha : a*12 ≤ A) (hb : 43+3*A < 43*a)
    (hs : (rowSites (afterNine lo hi) 2 3 A 12 m).all (fun w =>
      decide ((w.1 = Sieve.Edge.mk 36 12 4 1 12 3 9 ∧ w.2.endpoint = 36) ∨
        (w.1 = Sieve.Edge.mk 44 12 4 1 4 3 7 ∧ w.2.endpoint = 44))) = true) : False := by
  obtain ⟨T,h⟩ := hc.toNormal.horizontal_data
  apply h.weighted_poles ha hb
  intro t ht R W hp hr hd
  obtain ⟨H,z,M,B,u,v,D,c,k,path,q,he,hm⟩ :=
    h.row_site hc hm ht hl hh
  have hv := of_decide_eq_true (List.all_eq_true.mp hs _ hm)
  simp only [Sieve.Edge.mk.injEq,he] at hv
  change slice R 23 ≠ 0 ∧ 43*(W*slice _ 24).rootMultiplicity 0 ≤
    43*((slice R 23).rootMultiplicity 0+1)+3*(row T).rootMultiplicity t
  rcases hv with ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,hm⟩|⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,hm⟩
  · obtain ⟨hn,hx⟩ := nine_pole q.toBranch hp hr hd
    exact ⟨hn,by omega⟩
  obtain ⟨hz,hl⟩ := q.toBranch.single_orbit (l := 1) (by decide) (by decide +kernel)
  obtain ⟨hn,hx⟩ := Seven.four q.toBranch (by decide) hz hl hp hr hd
  exact ⟨hn,by norm_num at hx; omega⟩

/-- The weights 3/43 per root cover a primitive pole of order two at
36 and of order three at 44. The total is strictly below six. -/
theorem mixed_row {m : ℕ} (hc : Centered P Q 2 3 84 12 m) (h₀ : m = 36 ∨ m = 44) : False := by
  apply mixed_sites hc (by omega) (lo := 288) (hi := 293) (by decide) (by decide)
    (a := 7) (by decide) (by decide)
  rw [to293]
  rcases h₀ with rfl|rfl <;> decide +kernel

end J2.TwoEightyEight
