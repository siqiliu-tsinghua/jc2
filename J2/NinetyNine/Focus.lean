module

public import J2.NinetyNine.Input

/-!
# Isolating the only pole that can contribute to orders three and four
-/

@[expose] public section
noncomputable section
namespace J2.NinetyNine

open Residue
variable {K : Type*} [Field K] {P Q B R W : Plane K} {k m n i : ℕ}
  {z J : K} {f : Polynomial K}

open Polynomial in
theorem start_power (h : border P = f^n) (hf : f ≠ 0) (he : f.rootMultiplicity 0 = k) :
    Starts P (n*k) := by
  rw [row_order_zero] at he
  exact ⟨h.symm ▸ pow_ne_zero _ hf,by rw [h,trailing_pow _ hf,he]⟩

theorem Cluster.chart (h : Cluster k P Q R f J) (hk : 3 < 2*k) : Chart P Q 2 3 3 2 k :=
  ⟨by decide,by decide,by decide,by decide,hk,by decide,
    start_power h.first h.monic.ne_zero h.root,start_power h.second h.monic.ne_zero h.root,
    J,h.jn,by norm_num; exact h.equation⟩

open Polynomial in
theorem Cluster.shift [CharZero K] (h : Cluster k P Q R f J) (z : K) (hk : 3 < 2*f.rootMultiplicity z) :
    Chart (center z P) (center z Q) 2 3 3 2 (f.rootMultiplicity z) := by
  have hn := mt (comp_X_add_C_eq_zero_iff (t := z)).mp h.monic.ne_zero
  have he : (f.comp (X+C z)).rootMultiplicity 0 = f.rootMultiplicity z := by
    rw [order_comp h.monic.ne_zero (by rw [map_add,derivative_C]; simp),eval_add,
      eval_X,eval_C,zero_add]
  refine ⟨by decide,by decide,by decide,by decide,hk,by decide,start_power ?_ hn he,
    start_power ?_ hn he,J,h.jn,?_⟩
  · rw [border_center,h.first,pow_comp]
  · rw [border_center,h.second,pow_comp]
  · norm_num
    rw [center,localJac_subst_y,h.equation]
    simp [y]

variable [CharZero K] [IsAlgClosed K]

theorem Cluster.small (h : Cluster k P Q R f J) (hz : (border P).rootMultiplicity z ≤ 6) :
    (border P).rootMultiplicity z ≤ 2 := by
  rw [h.first,order_pow h.monic.ne_zero] at hz ⊢
  by_contra! hh
  have hl : 3 < 2*f.rootMultiplicity z := by omega
  have ht := (h.shift z hl).survives le_rfl
  rcases (show f.rootMultiplicity z = 2 ∨ f.rootMultiplicity z = 3 by omega) with he|he <;>
    rw [he] at ht <;> revert ht <;> decide +kernel

theorem Cluster.light (h : Cluster k P Q R f J) (hw : Piece P Q B W m 30)
    (hm : 0 < m) (hle : m ≤ 6) (hi : i ≤ 4) : entry W i (m-1) = 0 := by
  by_contra hn
  obtain ⟨z,l,U,V,hl,hl',hz,hv,hu,he⟩ := hw.pole hm (by omega : i < 30) hn
  have hh := h.small (hz.trans_le (hl'.trans hle))
  rw [hz] at hh
  have ht := hv.weight hl hu (show i+2*6 < 30 by omega) he (h.source.centered z) (by omega)
  interval_cases l <;> omega

open Polynomial in
theorem Cluster.focus (h : Cluster k P Q R f J) (hk : 6 ≤ k) (hk' : k < 9)
    (hi : i ≤ 4) (hr : entry R i 17 = 0) :
    ∃ U V : Plane K, Piece P Q U V (2*k) 30 ∧ border U = X^(2*k) ∧ entry V i (2*k-1) = 0 := by
  obtain ⟨g,hg,hgn⟩ := order_factor h.monic.ne_zero 0
  rw [h.root,map_zero,sub_zero] at hg
  have gm := h.monic
  rw [hg] at gm
  have hg' := (monic_X_pow k).of_mul_monic_left gm
  let l := 2*g.natDegree
  have hd := h.deg
  rw [hg,natDegree_mul (pow_ne_zero _ X_ne_zero) hg'.ne_zero,natDegree_X_pow] at hd
  have hh : 18 = 2*k+l := by unfold l; omega
  have he : border P = X^(2*k)*g^2 := by rw [h.first,hg,mul_pow,← pow_mul,mul_comm k]
  have hc : IsCoprime (X^(2*k)) (g^2) := by
    have hc := coprime_linear hgn
    rw [map_zero,sub_zero] at hc
    exact hc.pow_left.pow_right
  obtain ⟨B,hw,hB⟩ := h.jet
  rw [← hB] at he
  rw [hh] at hw
  have hl : 0 < l := by omega
  obtain ⟨B₁,B₂,R₁,R₂,h₁,h₂,e₁,_,hs⟩ := hw.split (by omega) hl (monic_X_pow _)
    (natDegree_X_pow _) (hg'.pow 2) (natDegree_pow _ _) he hc (by omega : i < 30)
  rw [h.light h₂ hl (by omega) hi,add_zero,← hh] at hs
  exact ⟨B₁,R₁,h₁,e₁,hs.symm.trans hr⟩

end J2.NinetyNine
