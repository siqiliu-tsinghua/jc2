module

public import J2.Residue.Lift

/-!
# Splitting a residue into contributions from its poles

A piece records a reduced numerator R/B of the form Q/P = R/B + H/V
to precision X^N. Its residue is the coefficient of Y^(m-1) in R.
-/

@[expose] public section
noncomputable section
namespace J2.Residue

variable {K : Type*} [Field K] {P Q B V R S : Plane K} {k l m N i : ℕ} {b v : Polynomial K}

structure Piece (P Q B R : Plane K) (m N : ℕ) : Prop where
  monic : MonicY B m
  low : Low R m
  data : ∃ V H Z T : Plane K, IsCoprime (border B) (border V) ∧
    P = B*V+x K^N*Z ∧ Q = R*V+H*B+x K^N*T

theorem whole (h : MonicY P m) (hr : Low R m) (hd : P ∣ Q-R) (N : ℕ) :
    Piece P Q P R m N := by
  obtain ⟨H,hH⟩ := hd
  exact ⟨h,hr,1,H,0,0,by rw [map_one]; exact ⟨0,1,by simp⟩,by simp,by linear_combination hH⟩

theorem cross (h : Low R k) (hv : MonicY V l) (hk : 0 < k) :
    slice (R*V) (k+l-1) = slice R (k-1) := by
  have hh : Bound (axis 1) R (↑(k-1:ℕ)) := by rw [Nat.cast_sub hk,Nat.cast_one]; exact h
  rw [show k+l-1 = k-1+l by omega,hh.slice_mul hv.bound,hv.top,mul_one]

theorem Piece.split (h : Piece P Q B R (k+l) N) (hk : 0 < k) (hl : 0 < l)
    (hb : b.Monic) (hbd : b.natDegree = k) (hv : v.Monic) (hvd : v.natDegree = l)
    (he : border B = b*v) (hc : IsCoprime b v) (hi : i < N) :
    ∃ B₁ B₂ R₁ R₂ : Plane K, Piece P Q B₁ R₁ k N ∧ Piece P Q B₂ R₂ l N ∧
      border B₁ = b ∧ border B₂ = v ∧
      entry R i (k+l-1) = entry R₁ i (k-1)+entry R₂ i (l-1) := by
  obtain ⟨B₁,B₂,A,h₁,h₂,e₁,e₂,ha⟩ := lift (N := N) hk hl h.monic hb hbd hv hvd he hc (by omega)
  obtain ⟨R₁,R₂,D,hr,hs,hd⟩ := split_num hk hl h₁ h₂ (by rwa [e₁,e₂]) h.low N
  obtain ⟨V,H,Z,T,hw,hp,hq⟩ := h.data
  rw [he] at hw
  refine ⟨B₁,B₂,R₁,R₂,⟨h₁,hr,B₂*V,R₂*V+H*B₂,A*V+Z,D*V+H*A+T,?_,?_,?_⟩,
    ⟨h₂,hs,B₁*V,R₁*V+H*B₁,A*V+Z,D*V+H*A+T,?_,?_,?_⟩,e₁,e₂,?_⟩
  · rw [map_mul,e₁,e₂]; exact hc.mul_right hw.of_mul_left_left
  · rw [hp,ha]; ring
  · rw [hq,ha,hd]; ring
  · rw [map_mul,e₂,e₁]; exact hc.symm.mul_right hw.of_mul_left_right
  · rw [hp,ha]; ring
  · rw [hq,ha,hd]; ring
  · rw [hd,entry_add,entry_x_pow_mul hi,add_zero,← slice_coeff,slice_add,
      cross hr h₂ hk,show k+l = l+k by omega,cross hs h₁ hl,Polynomial.coeff_add,
      slice_coeff,slice_coeff]

open Polynomial in
theorem coprime_linear {z : K} (hv : v.eval z ≠ 0) : IsCoprime (X-C z) v := by
  obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr (show (v-C (v.eval z)).IsRoot z by simp [IsRoot])
  refine ⟨-C ((v.eval z)⁻¹)*q, C ((v.eval z)⁻¹),?_⟩
  have he : C ((v.eval z)⁻¹)*C (v.eval z) = 1 := by rw [← map_mul,inv_mul_cancel₀ hv,map_one]
  linear_combination C ((v.eval z)⁻¹)*hq + he

open Polynomial in
theorem coprime_left_order {z : K} (hc : IsCoprime b v) (hb : b ≠ 0) (hk : 0 < k)
    (he : b.rootMultiplicity z = k) : (b*v).rootMultiplicity z = k := by
  have hz := (rootMultiplicity_pos hb).mp (he.symm ▸ hk)
  have hv : v.eval z ≠ 0 := by
    obtain ⟨a,c,h⟩ := hc
    intro h₀
    have ht := congrArg (eval z) h
    simp [h₀,hz.eq_zero] at ht
  have hn : v ≠ 0 := fun h => hv (by rw [h,eval_zero])
  rw [rootMultiplicity_mul (mul_ne_zero hb hn),rootMultiplicity_eq_zero hv,he,add_zero]

open Polynomial in
theorem Piece.pick [IsAlgClosed K] (h : Piece P Q B R m N) (hm : 0 < m)
    (hi : i < N) (hr : entry R i (m-1) ≠ 0) :
    ∃ (z : K) (k : ℕ) (U W : Plane K), 0 < k ∧ k ≤ m ∧ (border B).rootMultiplicity z = k ∧ Piece P Q U W k N ∧
      border U = (X-C z)^k ∧ entry W i (k-1) ≠ 0 := by
  induction m using Nat.strong_induction_on generalizing B R with
  | h m ih =>
    have h₀ := h.monic.border_ne
    have ht := h.monic.border_degree
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_root (border B) (by
      rw [degree_eq_natDegree h₀,ht]; simp [hm.ne'])
    obtain ⟨g,hg,hn⟩ := order_factor h₀ z
    have hgn : g ≠ 0 := fun he => hn (by rw [he,eval_zero])
    have hd := congrArg natDegree hg
    rw [ht,natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) hgn,natDegree_pow,
      natDegree_X_sub_C,mul_one] at hd
    have hng := h.monic.border_monic
    rw [hg] at hng
    have hk := (rootMultiplicity_pos h₀).mpr hz
    have hpow := (monic_X_sub_C z).pow ((border B).rootMultiplicity z)
    have hgm := hpow.of_mul_monic_left hng
    by_cases hgl : g.natDegree = 0
    · have hg' : g = 1 := hgm.natDegree_eq_zero.mp hgl
      rw [hg',mul_one] at hg
      exact ⟨z,m,B,R,hm,le_rfl,by omega,h,by rw [show m = (border B).rootMultiplicity z by omega]; exact hg,hr⟩
    clear ht
    subst m
    obtain ⟨B₁,B₂,R₁,R₂,h₁,h₂,e₁,e₂,he⟩ := h.split hk (Nat.pos_of_ne_zero hgl)
      hpow (by simp) hgm rfl hg (coprime_linear hn).pow_left hi
    by_cases hr₁ : entry R₁ i ((border B).rootMultiplicity z - 1) = 0
    · obtain ⟨w,k,U,W,hk,hle,hmul,hw,hu,hne⟩ := ih _ (by omega : g.natDegree <
        (border B).rootMultiplicity z + g.natDegree) h₂ (Nat.pos_of_ne_zero hgl) (by
          intro he'; rw [he,hr₁,he',add_zero] at hr; contradiction)
      rw [e₂] at hmul
      have hc := coprime_linear hn
      exact ⟨w,k,U,W,hk,by omega,by
        rw [hg,mul_comm]; exact coprime_left_order hc.pow_left.symm hgn hk hmul,hw,hu,hne⟩
    · exact ⟨z,_,B₁,R₁,hk,by omega,rfl,h₁,e₁,hr₁⟩

end J2.Residue
