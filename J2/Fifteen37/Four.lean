module

public import J2.Minors.Reflect
public import J2.Minors.Leading
public import J2.Residue.FirstWidth
public import J2.MomentOrder.Group
public import J2.Path.SingleOrbit
public import J2.Cover.Full
public import J2.Poles.Translate
public import J2.Poles.PrincipalBound

/-! # The fourth Hankel determinant at the single heavy root of step four -/

@[expose] public section
noncomputable section
namespace J2.Fifteen37
open Polynomial Residue Poles Minors Hankel

variable {K : Type*} [Field K] {P Q R H U V : Plane K}
    {u v a b z w t J : K} {f g A B T : K[X]} {m n i j l k : ℕ}
open scoped Classical

/-- A single heavy root on the crossing of step four. -/
structure Focus (k : ℕ) (P Q R : Plane K) (f : K[X]) (J : K) : Prop extends
    Data 2 3 8 3 24 5 P Q R f J where
  order : f.rootMultiplicity 0 = k
  light : ∀ t : K, t ≠ 0 → f.rootMultiplicity t ≤ 2

def evenRow (μ : ℕ → K) (j : ℕ) := if 2 ∣ j then μ (j/2) else 0

def minorAt (μ : ℕ → K) (i : ℕ) := μ i * μ (i+2) - μ (i+1) * μ (i+1)

theorem even_det (μ : ℕ → K) : (Matrix.of fun r s : Fin 4 =>
    evenRow μ (r.val+s.val)).det = minorAt μ 0 * minorAt μ 1 := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ,Matrix.det_fin_three,Matrix.submatrix_apply,Matrix.of_apply]
  norm_num [evenRow,minorAt,Fin.succAbove,Fin.castSucc,Fin.succ]
  ring

variable [CharZero K] [IsAlgClosed K]

theorem focus (h : Branch P Q H z 112 2 3 88 24 4 1 8 3 k)
    (hc : ((Sieve.Edge.mk 88 24 4 1 8 3 k).corners 2 3).all (fun t =>
      decide (t.2.sum < k+k) && t.2.all fun i => decide (i ≤ 2 ∨ i = k)) = true) :
    ∃ P Q R : Plane K, ∃ f J, Focus k P Q R f J := by
  obtain ⟨hz,hl⟩ := h.single_orbit (by decide) hc
  obtain ⟨U,V,R,J,g,_,_⟩ := Cover.full h (γ := 5) rfl rfl
  refine ⟨_,_,_,_,_,g.translate (z^4),?_,?_⟩
  · rw [order_comp g.monic.ne_zero (by rw [derivative_add,derivative_X,derivative_C]; simp),eval_add,eval_X,eval_C,zero_add,hz]
  intro t ht
  rw [order_comp g.monic.ne_zero (by rw [derivative_add,derivative_X,derivative_C]; simp),eval_add,eval_X,eval_C]
  exact hl _ (by simpa)

namespace Focus
variable (h : Focus k P Q R f J)
include h

theorem selected (hk : k = 15 ∨ k = 16) (hr : Read P (y K^j*Q) P 48 100 g) (hi : i ≤ 11) :
    Value P (y K^j*Q) (2*k) 100 i (g.coeff i) := by
  obtain ⟨T,ht,rfl⟩ := hr
  rw [slice_coeff]
  have hh := ht.select_local (z := 0) (i := i) (k := 2*k)
    (by rw [h.first,order_pow h.monic.ne_zero,h.order])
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
theorem blocked (hk : k = 15 ∨ k = 16) {μ : ℕ → K}
    (hn : minorAt μ 0 * minorAt μ 1 ≠ 0)
    (hw : ∀ {j i : ℕ} {v : K}, j ≤ 6 → 2*i ≤ 16+j →
      Value P (y K^j*Q) (2*k) 100 i v → v = if 2*i = 16+j then μ (j/2) else 0) :
    False := by
  have ht : Residue.Table P Q R 48 72 5 := h.table
  choose T hT using MomentOrder.moment_table ht (by decide) (by decide)
  let M := forward T 48
  have t : Minors.Table P Q P 48 100 3 M := forward_table hT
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
  have hs : Source (invert 5 48 P) (invert 5 72 Q) 224 336 2 :=
    ht.source h.source (by decide) (by decide) (by decide)
  exact hne (Minors.ceiling ht hT (by decide) (k := 125) (by decide)
    (MomentOrder.ratio_of_source hs) (by decide)
    (I := (Fin.val : Fin 4 → ℕ)) (J := Fin.val) (d := 3)
    (fun r => by omega) (fun s => by omega)
    (i := 38) (j := 522) (by simp [Fin.sum_univ_succ]) (by decide))

end Focus

end J2.Fifteen37
