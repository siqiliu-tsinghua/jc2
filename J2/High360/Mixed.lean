module

public import J2.High360.Data
public import J2.High360.Early
public import J2.NineTwelve.Fifth
public import J2.Minors.Leading
public import J2.Residue.Linear
public import J2.Poles.Opposed
public import J2.MomentOrder.Group

/-! # The mixed ninth and twelfth positions are separated by the first two moments -/

@[expose] public section
noncomputable section
namespace J2.High360
open Polynomial Poles Residue
open scoped Classical

open CommonRow Minors
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H U V T B W G : Plane K} {z u v a b t w J : K}
    {f g p L : K[X]} {m n i j k l N : ℕ} {M : ℕ → K[X]}

omit [CharZero K] [IsAlgClosed K] in
theorem Limit.two (hl : Limit M) (ht : Minors.Table P Q B 48 180 1 M)
    (he : ∀ j ≤ 2, X^13 ∣ M j) :
    AtIndex P Q 48 180 13 0 ∧ AtIndex P (y K*Q) 48 180 13 0 := by
  have h (j : ℕ) (hj : j ≤ 2) : At 13 (M j) ((M j).coeff 13) := by
    obtain ⟨L,hL⟩ := he j hj
    refine ⟨L,hL,?_⟩
    rw [hL,coeff_X_pow_mul',ite_eq_left le_rfl,tsub_self,coeff_zero_eq_eval_zero]
  have hd := At.det (r := fun _ : Fin 2 => 13) (s := fun _ => 0)
    (A := principal M 2)
    (G := Matrix.of fun i j : Fin 2 => (M (i.val+j.val)).coeff 13)
    (fun i j => h _ (by omega))
  have h₀ := hl.1 (he _ (by decide))
  have h₁ : (M 1).coeff 13 = 0 := by
    have hv := hd.coeff
    obtain ⟨q,hq,_⟩ := hd
    have hh := hl.2 ⟨q,hq⟩
    change (principal M 2).det.coeff 26 = _ at hv
    rw [hh,Matrix.det_fin_two] at hv
    norm_num [h₀] at hv
    exact hv
  obtain ⟨U,hU,hU'⟩ := ht 0 (by decide)
  obtain ⟨V,hV,hV'⟩ := ht 1 (by decide)
  rw [pow_zero,one_mul] at hU
  rw [pow_one] at hV
  exact ⟨⟨_,_,hU,by rw [← slice_coeff,hU',h₀]⟩,_,_,hV,by rw [← slice_coeff,hV',h₁]⟩

theorem mixed (h : Face 2 3 12 3 24 P Q f J) (ht : Minors.Table P Q B 48 180 1 M)
    (hl : Limit M) (h₉ : f.rootMultiplicity 0 = 9) (h₁₂ : f.rootMultiplicity b = 12)
    (h₃ : f.rootMultiplicity t = 3) : False := by
  have hb : b ≠ 0 := by rintro rfl; omega
  have hs (z : K) (hz : z ≠ 0) (hz' : z ≠ b) : f.rootMultiplicity z ≤ 3 := by
    have hh := three_orders h.monic.ne_zero hz hz' hb.symm
    rw [h₉,h₁₂,h.degree] at hh
    omega
  obtain ⟨i,hi⟩ := CommonRow.index h (z := b) (by omega) (by omega)
  obtain ⟨rfl,_⟩ := NineTwelve.force h h₁₂ h₃ hi
  have he (j : ℕ) (hj : j ≤ 2) : X^13 ∣ M j := by
    obtain ⟨R,hw,hR⟩ := ht j hj
    apply X_pow_dvd_iff.mpr
    intro i hi'
    rw [← hR,slice_coeff]
    by_contra hn
    obtain ⟨z,k,U,V,hk,_,hz,hv,hu,he⟩ := hw.pole (by decide) (by omega : i < 180) hn
    rw [h.first,order_pow h.monic.ne_zero] at hz
    have hy : Value (center z P) (center z (y K^j)*center z Q) k 180 i (entry V i (k-1)) := by
      rw [← map_mul]
      exact ⟨_,_,hv,hu,rfl⟩
    apply he
    by_cases h₁ : z = 0
    · subst z
      rw [h₉] at hz
      subst k
      exact delay9 h h₉ hi hy (l := 0) (by simp) (by decide) (by omega)
    by_cases h₂ : z = b
    · subst z
      rw [h₁₂] at hz
      subst k
      exact delay12 h h₁₂ h₃ hi hy (l := 0) (by simp) (by decide) (by omega)
    have := hs z h₁ h₂
    exact MomentOrder.light (h.source.centered z).single (l := 6) (by omega) (by decide)
      (by norm_num; omega) hk (by omega) hy
  obtain ⟨hx,hy⟩ := hl.two ht he
  obtain ⟨v,hv,hv'⟩ := h.opposed hx h₉ h₁₂ (by decide) (by decide) hb.symm hs
    (by decide) (by decide) (by decide)
  obtain ⟨w,hw,hw'⟩ := h.opposed_multiple hy h₉ h₁₂ (by decide) (by decide) hb.symm hs
    (by decide) (by decide) (by decide)
  rw [map_mul] at hw hw'
  obtain rfl := delay9 h h₉ hi hw (l := 1) (by simp [center,zoom]) (by decide) (by decide)
  have hx := hw'.add (hv'.pad (-b) 0)
  rw [pow_zero,one_mul,show center b (y K) = y K+MvPolynomial.C b from subst_y ..,map_neg,
    add_mul,neg_mul,add_neg_cancel_right] at hx
  have hv₀ := delay12 h h₁₂ h₃ hi hx (l := 5) (by simp [zoom]) (by decide) (by decide)
  have hn : -v = 0 := (mul_eq_zero.mp (by simpa only [neg_zero,zero_add] using hv₀)).resolve_left
    (neg_ne_zero.mpr hb)
  rw [hn] at hv'
  obtain ⟨d,_,hd⟩ := NineTwelve.power h h₁₂ h₃ hi hv'
  simp [h.jn] at hd

end J2.High360
