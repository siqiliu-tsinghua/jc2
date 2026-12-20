module

public import J2.Five400.Measure
public import J2.Residue.Division
public import J2.GD.Jet.Agree

/-! # Read the high columns of the quotient through the third variation -/

@[expose] public section
noncomputable section
namespace J2.Five400
open Polynomial Residue

variable {K : Type*} [Field K]
    {P Q H R U V G S T : Plane K} {f g l A B W p q D L F : K[X]}
    {u v z J a b d c : K} {i j k N m n : ℕ}

open Poles Cluster GD
open scoped Classical

variable {w t e x₁ x₂ r s : K}




private theorem short_read (h : AtIndex U V 9 64 i v) : AtIndex U V 9 4 i v := by
  obtain ⟨B,R,⟨hm,hl,W,H,Z,T,hc,hp,hq⟩,he⟩ := h
  refine ⟨B,R,⟨hm,hl,W,H,x K^60*Z,x K^60*T,hc,?_,?_⟩,he⟩
  · rw [← mul_assoc (x K^4),← pow_add]; exact hp
  · rw [← mul_assoc (x K^4),← pow_add]; exact hq

private theorem short_bound (hu : Bound (dir (-1) 5) U (5*m)) :
    ∃ U₀ Z : Plane K, Bound (axis 1) U₀ m ∧ U = U₀ + x K^4*Z := by
  let U₀ := ∑ d ∈ U.support.filter (fun d => d 0 < 4), MvPolynomial.monomial d (U.coeff d)
  have he (d : Exponent) : U₀.coeff d = if d 0 < 4 then U.coeff d else 0 := by
    dsimp only [U₀]
    rw [MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial,Finset.sum_ite_eq',Finset.mem_filter,
      MvPolynomial.mem_support_iff]
    by_cases h : U.coeff d = 0 <;> simp [h]
  have hdiv : x K^4 ∣ U-U₀ := by
    apply x_pow_dvd
    intro d hd
    by_contra! hn
    apply MvPolynomial.mem_support_iff.mp hd
    rw [MvPolynomial.coeff_sub,he,ite_eq_left hn,sub_self]
  obtain ⟨Z,hZ⟩ := hdiv
  refine ⟨U₀,Z,?_,by linear_combination hZ⟩
  intro d hd
  rw [MvPolynomial.mem_support_iff,he] at hd
  split at hd
  · have h := hu _ (MvPolynomial.mem_support_iff.mpr hd)
    rw [wt_dir] at h
    rw [wt_axis]
    omega
  · exact (hd rfl).elim

/-- To precision four, divide by a unit times a monic polynomial.
The quotient has vertical degree at most three. -/
private theorem short_division (hu : Bound (dir (-1) 5) U 45)
    (hv : Bound (dir (-1) 5) V 60) (ht : (border U).coeff 9 ≠ 0) :
    ∃ (B R W L Z T : Plane K), MonicY B 9 ∧ Low R 9 ∧ IsCoprime (border B) (border W) ∧
      Bound (axis 1) W 0 ∧ Bound (axis 1) L 3 ∧
      U = B*W+x K^4*Z ∧ V = R*W+W*L*B+x K^4*T := by
  obtain ⟨U₀,Z₀,h₁,h₂⟩ := short_bound (m := 9) (U := U) (by norm_num; exact hu)
  obtain ⟨V₀,T₀,h₃,h₄⟩ := short_bound (m := 12) (U := V) (by norm_num; exact hv)
  let a := slice U₀ 9
  have ha : a.eval 0 ≠ 0 := by
    rw [slice_border]
    rw [h₂,map_add,map_mul,map_pow,border_x,zero_pow (by decide : 4 ≠ 0),zero_mul,add_zero] at ht
    exact ht
  obtain ⟨u,v,huv⟩ := invert_unit ha 4
  have he : 1-along u*along a = x K^4*along v := by
    rw [← map_mul,← map_one along,← map_sub,huv,map_mul,map_pow,along_X]
  let B := along u*U₀+along (1-u*a)*y K^9
  have hb : MonicY B 9 := by
    refine ⟨(((along_bound u).mul h₁).mono (by omega)).add (along_term_bound _ _),?_⟩
    dsimp only [B]
    rw [slice_add,slice_along_mul,slice_along_term,ite_eq_left rfl]
    unfold a
    ring
  obtain ⟨L,hl,hr⟩ := hb.divide (by decide) ((along_bound u).mul h₃)
  refine ⟨B,along u*V₀-B*L,along a,L,Z₀+along v*(U₀-along a*y K^9),T₀+along v*V₀,
    hb,hr,?_,along_bound _,hl.mono (by omega),?_,?_⟩
  · rw [border_along]
    refine ⟨0, C ((a.eval 0)⁻¹),?_⟩
    rw [zero_mul,zero_add,← map_mul,inv_mul_cancel₀ ha,map_one]
  · dsimp only [B]
    rw [map_sub,map_one,map_mul]
    linear_combination h₂ + (U₀-along a*y K^9)*he
  · linear_combination h₄ + V₀*he

/-- The polynomial part of yV/U. The constant column is the ordinary residue.
Vanishing of the first moment adds one more equation, in column eight. -/
structure Strip (U V T : Plane K) (f : K[X]) : Prop where
  height : Bound (axis 1) T 4
  residue : Agree 4 (slice T 0) f
  row : ∀ i < 4, ∀ j ≥ 7, entry V i j = entry (U*T) i (j+1)

theorem strip (hu : Bound (dir (-1) 5) U 45) (hv : Bound (dir (-1) 5) V 60)
    (hd : (border U).natDegree = 9)
    (hr : ∀ i < 4, AtIndex U V 9 64 i (f.coeff i))
    (hs : ∀ i < 4, AtIndex U (y K*V) 9 64 i 0) :
    ∃ T, Strip U V T f := by
  have ht : (border U).coeff 9 ≠ 0 := by
    rw [← hd]
    exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (show 0 < (border U).natDegree by omega))
  obtain ⟨B,R,W,L,Z,F,hb,hl,hc,hw,hL,hp,hq⟩ := short_division hu hv ht
  have hpiece : Piece U V B R 9 4 := ⟨hb,hl,W,W*L,Z,F,hc,hp,hq⟩
  let T := y K*L+along (slice R 8)
  let S := y K*R-along (slice R 8)*B
  have hy : Bound (axis 1) (y K) 1 := (bound_y K (axis 1)).mono (by simp [axis])
  have hS : Bound (axis 1) S 8 := by
    have h₀ : Bound (axis 1) S (↑(9:ℕ)) :=
      ((hy.mul hl).mono (by omega)).sub (((along_bound _).mul hb.bound).mono (by omega))
    apply (h₀.drop_slice ?_).mono (by omega)
    dsimp only [S]
    rw [slice_sub,slice_along_mul,hb.top,mul_one,slice_y_mul,sub_self]
  have he : y K*V = S*W + W*T*B + x K^4*(y K*F) := by
    dsimp only [S,T]
    linear_combination y K*hq
  have hpiece' : Piece U (y K*V) B S 9 4 :=
    ⟨hb,hS.mono (by omega),W,W*T,Z,y K*F,hc,hp,he⟩
  refine ⟨T,((hy.mul hL).mono (by omega)).add ((along_bound _).mono (by omega)),?_,?_⟩
  · have hy₀ : slice (y K) 0 = 0 := by simpa using slice_y_pow (K := K) 1 0
    have ht₀ : slice T 0 = slice R 8 := by
      dsimp only [T]
      rw [slice_add,slice_mul,slice_along]
      simp [hy₀]
    rw [ht₀]
    apply Agree.of_coeff
    intro i hi
    rw [slice_coeff]
    exact unique hd (by decide) ⟨B,R,hpiece,rfl⟩ (short_read (hr i hi)) hi
  intro i hi j hj
  have hdiv : x K^4 ∣ y K*V-U*T-S*W := by
    refine ⟨y K*F-Z*T,?_⟩
    linear_combination he-T*hp
  have hzero : entry (S*W) i (j+1) = 0 := by
    rw [← slice_coeff]
    by_cases hm : j = 7
    · subst j
      have hv₀ : Agree 4 (slice S 8) 0 := by
        apply Agree.of_coeff
        intro k hk
        rw [slice_coeff,coeff_zero]
        exact unique hd (by decide) ⟨B,S,hpiece',rfl⟩ (short_read (hs k hk)) hk
      have h₁ : Bound (axis 1) S (↑(8:ℕ)) := hS
      have h₂ : Bound (axis 1) W (↑(0:ℕ)) := hw
      rw [show 7+1 = 8+0 by rfl,h₁.slice_mul h₂,(hv₀.mul (.refl _)).coeff hi,
        zero_mul,coeff_zero]
    · rw [(hS.mul hw).slice_zero (by omega),coeff_zero]
  have hh := x_dvd_entry hdiv hi (j+1)
  rwa [entry_sub,entry_sub,hzero,sub_zero,← slice_coeff,slice_y_mul,slice_coeff,sub_eq_zero] at hh

end J2.Five400
