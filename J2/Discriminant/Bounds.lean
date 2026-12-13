module

public import J2.Discriminant.Tier
public import J2.Light.Turn

/-! # The quadratic and cubic polynomials in the reciprocal coordinate -/

@[expose] public section
noncomputable section
namespace J2.Discriminant
open Residue OneFortyFour TwoRoots

variable {K : Type*} [Field K] {P Q F G U V H : Plane K} {z a b α β J : K}
  {r s n m i d e k l q : ℕ}

open MvPolynomial Moment

theorem Tier.corner (h : Tier F n m e a α) :
    (border (child n F)).coeff m ≠ 0 := by
  rw [h.edge,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow_mul',
    ite_eq_left (le_refl m),Nat.sub_self,Polynomial.coeff_zero_eq_eval_zero]
  simp [h.nz,h.unit]

theorem Tier.top (h : Tier F n m e a α) (hf : Bound (dir 1 1) F d)
    (hd : d = k+n) (hn : m ≤ n) :
    Top (axis 0) (rev d F) k := by
  apply top_of_mem (m := idx k m)
  · intro v hv
    obtain ⟨w,hw,rfl⟩ := reindex_hit hv
    have hu := h.low w hw
    rw [wt_inward] at hu
    rw [wt_axis,idx_left,Int.toNat_of_nonneg (sub_nonneg.mpr (hf w hw)),wt_dir]
    omega
  · rw [mem_support_iff,← entry,rev,hf.reindex_entry (i := n-m) (by omega)]
    have ht := h.corner
    rw [border_coeff,← entry,child,inward,h.low.dir_entry (i := n-m) (by decide) (by omega)] at ht
    exact ht
  · rw [wt_axis,idx_left]

theorem Tier.tilt (h : Tier F n m e a α) (hf : Bound (dir 1 1) F d)
    (hd : d = k+n) (hn : m ≤ n) (he : 3*k = m+e) (t : Coords K) :
    Bound (mixed 3 1) (t.tilt (rev d F)) e ∧
    Top (axis 1) (t.tilt (rev d F)) k ∧ Bound (dir 1 1) (t.tilt (rev d F)) d := by
  have hp : Bound (dir 1 1) (rev d F) d := hf.invert_level
  have hq := hf.reverse_slope h.bottom
  rw [show (3:ℤ)*1-4 = -1 by decide,show 3*(d:ℤ)+ -(3*(n:ℤ)+m) = e by omega] at hq
  refine ⟨hq.subst (t.first_bound _ _ (by decide) (by decide) (by decide)) ?_,
    t.tilt_top (h.top hf hd hn),hp.subst (t.first_bound _ _ (by decide) (by decide) (by decide)) ?_⟩
  · exact ((bound_x K _).C_mul (-t.a)).mono (by decide)
  · exact ((bound_x K _).C_mul (-t.a)).mono (by decide)

theorem swap_coeff (P : Plane K) (a b : K) (i j : ℕ) :
    entry (subst (C a*y K) (C b*x K) P) i j = a^j*b^i*entry P j i := by
  unfold entry
  conv_lhs => rw [P.as_sum,map_sum,coeff_sum]
  conv_rhs => rw [P.as_sum,coeff_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v hv
  rw [coeff_monomial,monomial_pair,map_mul,map_mul,map_pow,map_pow,subst_C,subst_x,subst_y,
    show C (P.coeff v)*((C a*y K)^v 0*(C b*x K)^v 1) =
      C (a^v 0*b^v 1*P.coeff v)*(x K^v 1*y K^v 0) by simp only [map_mul,map_pow]; ring,
    ← entry,entry_monomial]
  split
  · rename_i he
    rw [ite_eq_left (show v = idx j i from exp_ext (by simpa using he.2) (by simpa using he.1)),
      he.1,he.2]
  · rename_i he
    rw [ite_eq_right (show v ≠ idx j i by intro ht; apply he; simp [ht]),mul_zero]

theorem tilt_entry (t : Coords K) (h : Bound (axis 0) P k) (i : ℕ) :
    entry (t.tilt P) i k = t.t^k*(-t.a)^i*entry P k i := by
  have h₁ := t.first_bound (axis 1) (axis 0 0) (by decide) (by decide) (by decide)
  have h₂ : Bound (axis 1) t.second (axis 0 1) := (bound_x K _).C_mul _
  have hx : face (axis 1) (axis 0 0) t.first = C t.t*y K := by
    rw [Coords.first,map_add,map_add,(bound_x _ _).face_zero (by decide),
      (bound_C _ _).face_zero (by decide),face_C_mul,zero_add,add_zero]
    exact congrArg _ (isWeightedHomogeneous_X K (axis 1) 1).weightedHomogeneousComponent_same
  have hy : face (axis 1) (axis 0 1) t.second = t.second :=
    ((isWeightedHomogeneous_X K (axis 1) 0).C_mul _).weightedHomogeneousComponent_same
  rw [Coords.tilt,← entry_face (w := axis 1) (a := k) (by simp),h.face_subst h₁ h₂,
    hx,hy,Coords.second,swap_coeff,entry_face (by simp)]

variable {t : Coords K}

theorem finish_entry (hp : Bound (mixed 3 1) U e) (hq : Bound (axis 1) U k)
    (he : 3*k = m+e) (i : ℕ) :
    entry (t.finish e U) i k = entry U (m+i) k := by
  have hh : t.last = moveY (Polynomial.C t.L*Polynomial.X^2-Polynomial.C t.u*Polynomial.X) := by
    simp [Coords.last,moveY,sub_eq_add_neg,add_assoc]
  have he' : mixed 3 1 = dir (-1) 3 := by funext i; fin_cases i <;> rfl
  rw [Coords.finish,hh,← slice_coeff,(reindex_y (w := mixed 3 1) (e:ℤ) hq).slice_moveY,
    slice_coeff,he']
  rw [he'] at hp
  exact hp.dir_entry (by decide) (by omega)

theorem Tier.read (h : Tier F n m e a α) (hf : Bound (dir 1 1) F d)
    (hd : d = k+n) (hn : n = m+e) (he : 3*k = m+e) (t : Coords K)
    (hi : i ≤ e) :
    entry (t.finish e (t.tilt (rev d F))) i k =
      t.t^k*(-t.a)^(m+i)*(α*((Polynomial.X-Polynomial.C a)^e).coeff i) := by
  obtain ⟨hp,hq,_⟩ := h.tilt hf hd (by omega) he t
  have hx := h.top hf hd (by omega)
  rw [finish_entry hp hq.bound he,tilt_entry _ hx.bound,rev,
    hf.reindex_entry (i := e-i) (by omega)]
  have hb : (border (child n F)).coeff (m+i) = entry F (e-i) (m+i) := by
    rw [border_coeff,← entry,child,inward]
    exact h.low.dir_entry (by decide) (by omega)
  rw [← hb,h.edge,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow_mul',
    ite_eq_left (by omega),Nat.add_sub_cancel_left]

def trans (t : Coords K) (e d : ℕ) (F : Plane K) := t.finish e (t.tilt (rev d F))

theorem Tier.box (h : Tier F n m e a α) (hf : Bound (dir 1 1) F d)
    (hd : d = k+n) (hn : n = m+e) (he : 3*k = m+e) (hp : Bound (mixed 4 1) P d)
    (ht : F = t.pulled d P) :
    Box (trans t e d F) e k ∧ entry (trans t e d F) 0 k ≠ 0 ∧
      entry (trans t e d F) e k ≠ 0 := by
  obtain ⟨hu,hv,_⟩ := h.tilt hf hd (by omega) he t
  obtain ⟨b,hb⟩ := t.V0
  have hr := t.returns hp ht hf hu
  refine ⟨⟨hr.bound t.W0 hb,?_⟩,?_,?_⟩
  · exact (reindex_y (w := mixed 3 1) (e:ℤ) hv.bound).subst (bound_x _ _)
      (((bound_y K _).add (((bound_x K _).C_mul t.u).mono (by decide))).sub
        ((((bound_x K _).pow 2).C_mul t.L).mono (by decide)))
  · rw [trans,h.read hf hd hn he _ (Nat.zero_le _),Polynomial.coeff_zero_eq_eval_zero]
    simp [h.nz,t.an,t.tn,h.unit]
  · rw [trans,h.read hf hd hn he _ le_rfl]
    simp [sub_eq_add_neg,← map_neg,Polynomial.coeff_X_add_C_pow,t.an,t.tn,h.unit]

theorem Tier.next [CharZero K] (h : Tier F n m e a α) (hf : Bound (dir 1 1) F d)
    (hd : d = k+n) (hn : n = m+e) (he : 3*k = m+e) (t : Coords K) (he' : 0 < e) :
    entry (trans t e d F) (e-1) k ≠ 0 := by
  rw [trans,h.read hf hd hn he _ (by omega),← Polynomial.coeff_C_mul]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ t.tn) (pow_ne_zero _ (neg_ne_zero.mpr t.an)))
    (coeff_second_power h.nz he' h.unit)

structure Rows (P Q : Plane K) (J u L a c : K) : Prop where
  small : Box P 2 8
  big : Box Q 3 12
  a₈ : entry P 0 8 ≠ 0
  c₈ : entry P 1 8 ≠ 0
  d₈ : entry P 2 8 ≠ 0
  b₁₂ : entry Q 0 12 ≠ 0
  a₀ : (border P).coeff 0 = 0
  b₀ : (border Q).coeff 0 = 0
  c₀ : (coeffX P 1).coeff 0 = u*(border P).coeff 1
  jn : J ≠ 0
  source : localJac 2 3 P Q = target u L a c J

theorem rows [CharZero K] [IsAlgClosed K] (h : Branch P Q H z 64 2 3 48 16 4 1 16 3 12) :
    ∃ (U V : Plane K) (J u L a c : K), Rows U V J u L a c := by
  obtain ⟨s,F,G,J,a,α,β,hJ,ht,hu,hF,hG,hf,hg,hj⟩ := input h
  obtain ⟨hp,hp₁,hp₂⟩ := hF.box hf (k := 8) rfl rfl rfl h.leading_left.bound ht
  obtain ⟨hq,hq₁,_⟩ := hG.box hg (k := 12) rfl rfl rfl h.leading_right.bound hu
  exact ⟨_,_,_,_,_,_,_,hp,hq,hp₁,hF.next hf rfl rfl rfl s (by decide),hp₂,hq₁,
    s.constant _ (by decide),s.constant _ (by decide),s.linear _,
    mul_ne_zero (neg_ne_zero.mpr hJ) s.tn,
    s.finish_jac (hF.tilt hf (k := 8) rfl (by decide) rfl s).1
      (hG.tilt hg (k := 12) rfl (by decide) rfl s).1 (s.tilt_jac hj)⟩

end J2.Discriminant
