module

public import J2.OneFortyFour.Divide
public import J2.Path.Sieve

/-! # The two ways of reaching the same eighteen roots -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2

variable {K : Type*} [Field K] {P Q H U V : Plane K} {z : K}
  {r s g M B p q u v l D c a b n : ℕ}

theorem PositiveSide.col_zero (h : PositiveSide P Q H r s g M B p q u v l D c) :
    (col H).rootMultiplicity 0 = q := by
  have hx := profile_bottom h.homogeneous (by decide : (0:Fin 2) ≠ 1)
    (by rw [mixed_one]; exact h.up.ne') h.nz
  have hy := profile_bottom h.homogeneous (by decide : (1:Fin 2) ≠ 0)
    (by rw [mixed_zero]; exact neg_ne_zero.mpr h.vp.ne') h.nz
  rw [profile_zero,← row_order_zero,h.zero] at hx
  have he : (u:ℤ)*q-v*p = D := by
    have ha := h.weight
    rw [h.width,h.rise] at ha
    push_cast at ha
    linear_combination -ha
  obtain ⟨m,hm,h₁⟩ := hx.realized
  obtain ⟨w,hw,h₂⟩ := hy.realized
  have h₃ := wt_eq_of_mem h.homogeneous hm
  have h₄ := wt_eq_of_mem h.homogeneous hw
  have h₅ := hx.bound _ hw
  have h₆ := hy.bound _ hm
  simp only [wt_neg,wt_axis,wt_mixed,neg_le_neg_iff,neg_inj] at h₁ h₂ h₃ h₄ h₅ h₆
  have h₇ := mul_le_mul_of_nonneg_left h₅ (Int.natCast_nonneg v)
  change (w 1:ℤ) = (col H).natTrailingDegree at h₂
  rw [row_order_zero]
  have hu : (0:ℤ) < u := by exact_mod_cast h.up'
  apply Nat.cast_injective (R := ℤ)
  apply mul_left_cancel₀ hu.ne'
  change ((col H).natTrailingDegree:ℤ) ≤ (m 1:ℤ) at h₆
  rw [← h₂] at h₆ ⊢
  rw [h₁] at h₃
  have hh := mul_le_mul_of_nonneg_left h₆ hu.le
  omega

namespace OneFortyFour
open Residue

theorem stage (hc : Chart P Q 2 3 12 3 9) (hp : Level (dir 1 5) P 24)
    (hq : Level (dir 1 5) Q 36) (hd : (border P).natDegree = 24) :
    ∃ (a J : K) (R : Plane K), a ≠ 0 ∧ Stage (C a*P) Q R J := by
  let a := (border P).leadingCoeff⁻¹
  have ha := inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hc.first.ne)
  have hb : Bound (dir 1 (↑(5:ℕ))) (C a*P) (↑(24:ℕ)*↑(5:ℕ)) := hp.C_mul a
  have hm : MonicY (C a*P) 24 := by
    refine ⟨hb.axis_of_level (by decide),?_⟩
    rw [hb.slice_corner,map_mul,border_C,Polynomial.coeff_C_mul,← hd,
      Polynomial.coeff_natDegree,inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hc.first.ne),map_one]
  obtain ⟨R,ht⟩ := table hm (by decide) (by decide) hb (n := 36) hq
  obtain ⟨J,hn,hJ⟩ := hc.equation
  have ht' := Polynomial.C_ne_zero.mpr ha
  refine ⟨a,a*J,R,ha,ht,⟨?_,?_⟩,hc.second,mul_ne_zero ha hn,?_⟩
  · rw [map_mul,border_C]; exact mul_ne_zero ht' hc.first.ne
  · rw [map_mul,border_C,Polynomial.natTrailingDegree_mul ht' hc.first.ne,
      Polynomial.natTrailingDegree_C,zero_add,hc.first.ord]
  · simpa using (localJac_scale 24 36 P Q a 1).trans
      (show C (a*1)*localJac 24 36 P Q = C (a*J)*x K^57 by
        rw [mul_one,show localJac 24 36 P Q = C J*x K^57 from hJ,← mul_assoc,← map_mul])

theorem connection (hu : Bound (mixed 4 1) P (↑(a:ℕ))) (hv : Bound (mixed 3 1) P (↑(b:ℕ)))
    (he : a = b+n) :
    Bound (inward 1 1) (reindex (mixed 4 1) a 1 P) (-(n:ℤ)) ∧
    child n (reindex (mixed 4 1) a 1 P) = reindex (mixed 3 1) b 1 P := by
  have hw (m : Exponent) (hm : m ∈ P.support) :
      -(n:ℤ)-wt (inward 1 1) (idx (a-wt (mixed 4 1) m).toNat (m 1)) =
        b-wt (mixed 3 1) m := by
    rw [wt_inward,idx_left,idx_right,Int.toNat_of_nonneg (sub_nonneg.mpr (hu m hm)),
      wt_mixed,wt_mixed]; omega
  constructor
  · intro d hd
    obtain ⟨m,hm,rfl⟩ := reindex_hit hd
    exact sub_nonneg.mp ((hw m hm).symm ▸ sub_nonneg.mpr (hv m hm))
  · rw [child,P.as_sum,map_sum,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro m hm
    rw [reindex_monomial,reindex_monomial,reindex_monomial,idx_right,hw m hm]

variable [CharZero K] [IsAlgClosed K]

theorem exclude24 (h : Branch P Q H z 48 2 3 24 9 3 1 3 2 8)
    (s : PositiveSide P Q U 2 3 48 36 12 24 9 4 1 l 12 3) : False := by
  obtain ⟨a,b,ha,hb,h₁,h₂⟩ := h.powers
  obtain ⟨a',b',ha',hb',he,hf⟩ := s.powers
  obtain ⟨J,hj,hJ⟩ := h.minimal.keller
  have hu : Bound (mixed 4 1) P (↑(24:ℕ)) := s.first.bound
  have hv : Bound (mixed 4 1) Q (↑(36:ℕ)) := s.second.bound
  have hp : Bound (mixed 3 1) P (↑(6:ℕ)) := h.leading_left.bound
  have hq : Bound (mixed 3 1) Q (↑(9:ℕ)) := h.leading_right.bound
  have hz : (profile 1 U).rootMultiplicity 0 = 9 := s.col_zero
  have hn : profile 1 U ≠ 0 := s.col_ne
  let F := reindex (mixed 4 1) (↑(24:ℕ)) 1 P
  let G := reindex (mixed 4 1) (↑(36:ℕ)) 1 Q
  have hc : Chart F G 2 3 12 3 9 := by
    refine ⟨by decide,by decide,by decide,by decide,by decide,by decide,?_,?_,
      -1*J,mul_ne_zero (by simp) hj,?_⟩
    · simpa [F] using starts_reindex hu ha' he hn hz
    · simpa [G] using starts_reindex hv hb' hf hn hz
    · simpa [F,G] using column_source hu hv hJ
  have ht := hu.column
  have ht' := hv.column
  rw [h.degrees.left] at ht
  rw [h.degrees.right] at ht'
  have hd : (border F).natDegree = 24 := by
    unfold F
    rw [hu.border_reindex]
    change (col (face (mixed 4 1) _ P)).natDegree = _
    rw [show face (mixed 4 1) (↑(24:ℕ)) P = _ from he,map_mul,map_pow,col_C,
      Polynomial.natDegree_C_mul ha',Polynomial.natDegree_pow,s.col_degree]
  obtain ⟨c,J',R,hc',g⟩ := stage hc ht ht' hd
  obtain ⟨hp',hu'⟩ := connection hu hp (n := 18) rfl
  obtain ⟨hq',hv'⟩ := connection hv hq (n := 27) rfl
  refine g.at_eight (hp'.C_mul _) hq' h.col_ne h.col_degree h.col_order (mul_ne_zero hc' ha) hb ?_ ?_
  · change border (child 18 (C c*reindex _ _ _ P)) = _
    rw [child,reindex_C_mul,map_mul,border_C,← child,hu',hp.border_reindex]
    change _ * col (face _ _ P) = _
    rw [show face (mixed 3 1) (↑(6:ℕ)) P = _ from h₁,map_mul,map_pow,col_C,map_mul,mul_assoc]
  · unfold G
    rw [hv',hq.border_reindex]
    change col (face _ _ Q) = _
    rw [show face (mixed 3 1) (↑(9:ℕ)) Q = _ from h₂,map_mul,map_pow,col_C]

theorem from36 (h : Branch P Q H z 48 2 3 36 12 4 1 12 3 9) :
    ∃ (P₀ Q₀ U V S H : Plane K) (J : K), Bound (mixed 4 1) P₀ 24 ∧ Bound (mixed 4 1) Q₀ 36 ∧
      Moved (reindex (mixed 4 1) 24 1 P₀) (reindex (mixed 4 1) 36 1 Q₀) U V ∧
      Stage U V S J ∧ Tie U V 2 3 9 5 4 ∧ Split U V H 2 3 9 5 4 ∧
      (col H).rootMultiplicity 0 = 5 := by
  obtain ⟨U,V,hm,hc,hp,hq,hd⟩ := h.column_input (γ := 5) rfl rfl
  obtain ⟨a,J,R,_,g⟩ := stage hc hp hq hd
  obtain ⟨U',V',S,H',path,g',t,s,he⟩ := g.divide
  refine ⟨C a*P,Q,U',V',S,H',J,h.leading_left.bound.C_mul _,h.leading_right.bound,
    Moved.path ?_ path,g',t,s,he⟩
  obtain ⟨f,hf,hu,hv⟩ := hm
  refine ⟨f,hf,?_,hv⟩
  rw [hu,reindex_C_mul,map_mul,subst_C]
  rfl

end OneFortyFour
end J2
