module

public import J2.LightRows.Sides
public import J2.ThreeNineteen.Table
public import J2.DoubleTests.Exclude

/-! # The seven double-root tests with two other places of multiplicity seven -/

@[expose] public section
noncomputable section
namespace J2.LightRows
open Polynomial Residue Poles PairColumns

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H T : Plane K} {z : K}
variable {B G : Plane K} {f : K[X]} {J : K} {r s D c m a b i N : ℕ}

/-- Before the double-root index every local term is zero, including
at the simple roots. No symmetry of the column is needed here. -/
theorem double_delay (h : Face r s D c m P Q f J)
    (ht : ∀ t, f.rootMultiplicity t ≤ 2)
    (hc : c ≤ D) (hd : D < c*2) (hm : 0 < m)
    (hs : Sieve.children r s D c 2 (Sieve.survives r s 2) = false)
    (hb : 0 < b) (hab : a.Coprime b) (he : b*((r+s)*D-c) = a*((r+s)*2-1))
    (hi : b*i+a*(r*2-1) = a*(s*2)) (hn : a*(r*2)+a*(s*2) ≤ b*N)
    (hl : i+2*(r*D) < N)
    (hw : ((↑(r*D:ℕ):ℤ)+i-↑(s*D:ℕ))*r < ↑(r*D:ℕ))
    (hp : Piece P (G*Q) B T (r*m) N) : X^i ∣ slice T (r*m-1) := by
  apply X_pow_dvd_iff.mpr
  intro j hj
  have hr := h.left
  have hv : AtIndex P (G*Q) (r*m) N j ((slice T (r*m-1)).coeff j) :=
    ⟨_,_,hp,(slice_coeff T j (r*m-1)).symm⟩
  obtain ⟨w,hw',hu⟩ := hv.root_sum (c := 1) (by rw [map_one,one_mul,h.first])
    one_ne_zero h.monic h.degree (by omega) hm (by omega)
  rw [← hw']
  refine Finset.sum_eq_zero fun t hmem => ?_
  have hz := (GD.root_mem h.monic.ne_zero).mp hmem
  have hw₀ := hu t ((rootMultiplicity_pos h.monic.ne_zero).mp hz)
  by_cases h₂ : f.rootMultiplicity t = 2
  · rw [h₂] at hw₀
    exact weight_early (h.chart h₂ hd) hs hab he
      ((Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hj hb) _).trans_eq hi) hn hw₀
  rw [show f.rootMultiplicity t = 1 by have := ht t; omega,mul_one] at hw₀
  obtain ⟨_,_,hu',hb,hh⟩ := hw₀
  by_contra hh'
  apply hw.not_ge
  apply le_trans (hu'.power_weight (by omega) hb (by omega : j+2*(r*D) < N)
    (hh.trans_ne hh') ((h.source.multiple G).centered t)
    (by exact_mod_cast (show c*r ≤ r*D by rw [mul_comm]; exact Nat.mul_le_mul_left _ hc)))
  exact mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)

theorem thirtyThird (g : Routed P Q H z 2 3 84 21 70 21 7 2 7 5 2 ⟨70,7,[]⟩) : False := by
  obtain ⟨T,h⟩ := g.centered.toNormal.horizontal_data
  have hs := light h g.centered (by decide) (lo := 315) (hi := 319)
    (by decide) (by decide) (d := 7) (by rw [Sieve.to319]; decide +kernel)
  obtain ⟨U,V,J,hf,ht⟩ := series g.toBranch (h.minimal.horizontal h.left)
    (by decide) (e := 14) rfl
  have r := DoubleTests.roots g.toBranch (by decide) (by decide +kernel)
  apply r.exclude hf rfl (by decide) (by decide) (by decide) (l := 7)
    (by decide) (by decide +kernel) (a := 10) (b := 3) (by decide) (.inl rfl)
    rfl rfl (i := 10) rfl (N := 128) (by decide) (by decide) (by decide)
  exact tests (m := 70) h (h.order_zero g.centered) hs ht (by decide) (by decide)
    (k := 4) (by decide) (by decide) (by decide)
    (fun _ _ {_ _} hp => double_delay hf r.small (by decide) (by decide) (by decide)
      (by decide +kernel) (a := 10) (b := 3) (by decide) (by decide) rfl rfl
      (by decide) (by decide) (by decide) hp)
    (by intro j hj; omega)

end J2.LightRows
