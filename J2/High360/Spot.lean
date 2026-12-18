module

public import J2.RationalMinors.Crossing
public import J2.Fifteen37.Four

/-! # The fourth Hankel determinant in the presence of a light horizontal site -/

@[expose] public section
noncomputable section
namespace J2.High360
open Polynomial Poles Residue
open scoped Classical

open Minors Hankel Fifteen37
variable {K : Type*} [Field K] {P Q R H U V : Plane K}
    {u v a b z w t J δ : K} {f g A B T L : K[X]} {m n i j l k : ℕ} {M : ℕ → K[X]}

structure Spot (k : ℕ) (P Q R : Plane K) (f : K[X]) (J : K) (M : ℕ → K[X]) : Prop extends
    Face 2 3 8 3 24 P Q f J where
  order : f.rootMultiplicity 0 = k
  light : ∀ t : K, t ≠ 0 → f.rootMultiplicity t ≤ 2
  table : Minors.Table P Q R 48 100 3 M
  eqn : border R = border P
  cap : RationalMinors.Cap 48 176 4 8 100 3 M

variable [CharZero K] [IsAlgClosed K]

theorem spot (g : Routed P Q H z 2 3 96 24 88 24 4 1 8 3 k ⟨88,8,[]⟩)
    (hc : ((Sieve.Edge.mk 88 24 4 1 8 3 k).corners 2 3).all (fun t =>
      decide (t.2.sum < k+k) && t.2.all fun i => decide (i ≤ 2 ∨ i = k)) = true) :
    ∃ P Q R : Plane K, ∃ f J M, Spot k P Q R f J M := by
  obtain ⟨hz,hl⟩ := g.toBranch.single_orbit (by decide) hc
  obtain ⟨U,V,J,D,L,h,ht,he,hb⟩ := RationalMinors.crossing g.toBranch g.centered
    (by decide) (by decide) (e := 8) (by decide) (N := 100) (by decide) 3 (z^4)
  refine ⟨_,_,_,_,_,_,h,?_,?_,ht,he,hb⟩
  · rw [order_comp (GD.unit_monic g.col_ne).ne_zero (by rw [derivative_add,derivative_C]; simp),eval_add,eval_X,eval_C,zero_add,hz]
  intro t ht
  rw [order_comp (GD.unit_monic g.col_ne).ne_zero (by rw [derivative_add,derivative_C]; simp),eval_add,eval_X,eval_C]
  exact hl _ (by simpa)

theorem Spot.selected (h : Spot k P Q R f J M) (hk : k = 15 ∨ k = 16) (hr : Read P (y K^j*Q) R 48 100 g) (hi : i ≤ 11) :
    Value P (y K^j*Q) (2*k) 100 i (g.coeff i) := by
  obtain ⟨T,ht,rfl⟩ := hr
  rw [slice_coeff]
  have hh := ht.select_local (z := 0) (i := i) (k := 2*k)
    (by rw [h.eqn,h.first,order_pow h.monic.ne_zero,h.order])
    (by omega) (by omega) (by omega)
  suffices Value (center 0 P) (center 0 (y K^j*Q)) (2*k) 100 i (entry T i (48-1)) by
    simpa [center] using this
  apply hh
  intro z l v hz hl he hv
  rw [h.first,order_pow h.monic.ne_zero] at he
  have := h.light z hz
  rw [map_mul] at hv
  exact MomentOrder.light (h.source.centered z).single (l := 4) (by omega)
    (by decide) (by omega) hl (by omega) hv

/-- A local computation through the sixth moment, with the lower
coefficients set to zero, determines the first determinant term. -/
theorem Spot.blocked (h : Spot k P Q R f J M) (hk : k = 15 ∨ k = 16) {μ : ℕ → K}
    (hn : minorAt μ 0 * minorAt μ 1 ≠ 0)
    (hw : ∀ {j i : ℕ} {v : K}, j ≤ 6 → 2*i ≤ 16+j →
      Value P (y K^j*Q) (2*k) 100 i v → v = if 2*i = 16+j then μ (j/2) else 0) :
    False := by
  have t := h.table
  have he {i j : ℕ} (hj : j ≤ 6) (hi : 2*i ≤ 16+j) :
      (M j).coeff i = if 2*i = 16+j then μ (j/2) else 0 :=
    hw hj hi (h.selected hk (t j hj) (by omega))
  have ha (j : ℕ) (hj : j ≤ 6) : At (16+j) (expand K 2 (M j)) (evenRow μ j) := by
    have hd : X^(16+j) ∣ expand K 2 (M j) := by
      apply X_pow_dvd_iff.mpr
      intro i hi
      rw [coeff_expand (by decide)]
      split
      · rw [he hj (by omega),ite_eq_right (by omega)]
      exact rfl
    obtain ⟨W,hW⟩ := hd
    refine ⟨W,hW,?_⟩
    have hx : W.coeff 0 = (expand K 2 (M j)).coeff (16+j) := by
      rw [hW,coeff_X_pow_mul',ite_eq_left le_rfl,tsub_self]
    rw [← coeff_zero_eq_eval_zero,hx,coeff_expand (by decide),evenRow]
    split
    · rw [he hj (by omega),ite_eq_left (by omega),ite_eq_left (by omega)]
    rw [ite_eq_right (by omega)]
  let π := (expand K 2).toRingHom
  let step (r : Fin 4) := 8+r.val
  have hh := At.det (A := π.mapMatrix (block M (Fin.val : Fin 4 → ℕ) Fin.val))
    (G := Matrix.of fun r s : Fin 4 => evenRow μ (r.val+s.val)) (r := step) (s := step)
    (fun r s => by
      rw [show step r+step s = 16+(r.val+s.val) by unfold step; omega]
      exact ha _ (by omega))
  rw [show (∑ r, step r)+(∑ r, step r) = 38*2 by simp [Fin.sum_univ_succ,step],
    ← RingHom.map_det,even_det] at hh
  have hne := hh.coeff.trans_ne hn
  change (expand K 2 _).coeff (38*2) ≠ 0 at hne
  rw [coeff_expand_mul (by decide : 0 < 2)] at hne
  apply hne
  apply h.cap (h := 4) (n := 58) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨W,hW,_⟩ := hh
  apply X_pow_dvd_iff.mpr
  intro j hj
  rw [← coeff_expand_mul (by decide : 0 < 2)]
  change expand K 2 (principal M 4).det = _ at hW
  rw [hW]
  exact X_pow_dvd_iff.mp (dvd_mul_right _ _) _ (by omega)

end J2.High360
